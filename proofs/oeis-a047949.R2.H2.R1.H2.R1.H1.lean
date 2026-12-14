import OMAReductions.R_oeis_a047949_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20151 : ∀ n : ℕ, 20151 ≤ n → n ≤ 20650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨345, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C20651 : ∀ n : ℕ, 20651 ≤ n → n ≤ 21150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21151 : ∀ n : ℕ, 21151 ≤ n → n ≤ 21650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨145, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C21651 : ∀ n : ℕ, 21651 ≤ n → n ≤ 22150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22151 : ∀ n : ℕ, 22151 ≤ n → n ≤ 22650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨161, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨345, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C22651 : ∀ n : ℕ, 22651 ≤ n → n ≤ 23150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23151 : ∀ n : ℕ, 23151 ≤ n → n ≤ 23650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C23651 : ∀ n : ℕ, 23651 ≤ n → n ≤ 24150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24151 : ∀ n : ℕ, 24151 ≤ n → n ≤ 24650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨175, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨187, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C24651 : ∀ n : ℕ, 24651 ≤ n → n ≤ 25150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨525, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨399, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25151 : ∀ n : ℕ, 25151 ≤ n → n ≤ 25650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨175, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨215, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C25651 : ∀ n : ℕ, 25651 ≤ n → n ≤ 26150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26151 : ∀ n : ℕ, 26151 ≤ n → n ≤ 26650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C26651 : ∀ n : ℕ, 26651 ≤ n → n ≤ 27150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27151 : ∀ n : ℕ, 27151 ≤ n → n ≤ 27650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨375, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨375, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C27651 : ∀ n : ℕ, 27651 ≤ n → n ≤ 28150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28151 : ∀ n : ℕ, 28151 ≤ n → n ≤ 28650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨181, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨435, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C28651 : ∀ n : ℕ, 28651 ≤ n → n ≤ 29150 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29151 : ∀ n : ℕ, 29151 ≤ n → n ≤ 29650 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C29651 : ∀ n : ℕ, 29651 ≤ n → n ≤ 30000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨387, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩

end OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H2_R1_H2_R1.H1 := by
  intro n h1 h2 x0 x1
  by_cases c20151 : n ≤ 20650
  · exact C20151 n (by omega) c20151 x0 x1
  by_cases c20651 : n ≤ 21150
  · exact C20651 n (by omega) c20651 x0 x1
  by_cases c21151 : n ≤ 21650
  · exact C21151 n (by omega) c21151 x0 x1
  by_cases c21651 : n ≤ 22150
  · exact C21651 n (by omega) c21651 x0 x1
  by_cases c22151 : n ≤ 22650
  · exact C22151 n (by omega) c22151 x0 x1
  by_cases c22651 : n ≤ 23150
  · exact C22651 n (by omega) c22651 x0 x1
  by_cases c23151 : n ≤ 23650
  · exact C23151 n (by omega) c23151 x0 x1
  by_cases c23651 : n ≤ 24150
  · exact C23651 n (by omega) c23651 x0 x1
  by_cases c24151 : n ≤ 24650
  · exact C24151 n (by omega) c24151 x0 x1
  by_cases c24651 : n ≤ 25150
  · exact C24651 n (by omega) c24651 x0 x1
  by_cases c25151 : n ≤ 25650
  · exact C25151 n (by omega) c25151 x0 x1
  by_cases c25651 : n ≤ 26150
  · exact C25651 n (by omega) c25651 x0 x1
  by_cases c26151 : n ≤ 26650
  · exact C26151 n (by omega) c26151 x0 x1
  by_cases c26651 : n ≤ 27150
  · exact C26651 n (by omega) c26651 x0 x1
  by_cases c27151 : n ≤ 27650
  · exact C27151 n (by omega) c27151 x0 x1
  by_cases c27651 : n ≤ 28150
  · exact C27651 n (by omega) c27651 x0 x1
  by_cases c28151 : n ≤ 28650
  · exact C28151 n (by omega) c28151 x0 x1
  by_cases c28651 : n ≤ 29150
  · exact C28651 n (by omega) c28651 x0 x1
  by_cases c29151 : n ≤ 29650
  · exact C29151 n (by omega) c29151 x0 x1
  exact C29651 n (by omega) h2 x0 x1
