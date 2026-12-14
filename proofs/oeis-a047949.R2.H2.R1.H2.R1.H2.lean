import OMAReductions.R_oeis_a047949_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30001 : ∀ n : ℕ, 30001 ≤ n → n ≤ 30500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨447, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨145, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C30501 : ∀ n : ℕ, 30501 ≤ n → n ≤ 31000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨525, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31001 : ∀ n : ℕ, 31001 ≤ n → n ≤ 31500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C31501 : ∀ n : ℕ, 31501 ≤ n → n ≤ 32000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨417, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨233, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32001 : ∀ n : ℕ, 32001 ≤ n → n ≤ 32500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C32501 : ∀ n : ℕ, 32501 ≤ n → n ≤ 33000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33001 : ∀ n : ℕ, 33001 ≤ n → n ≤ 33500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C33501 : ∀ n : ℕ, 33501 ≤ n → n ≤ 34000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34001 : ∀ n : ℕ, 34001 ≤ n → n ≤ 34500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨145, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C34501 : ∀ n : ℕ, 34501 ≤ n → n ≤ 35000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨345, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35001 : ∀ n : ℕ, 35001 ≤ n → n ≤ 35500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C35501 : ∀ n : ℕ, 35501 ≤ n → n ≤ 36000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨163, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36001 : ∀ n : ℕ, 36001 ≤ n → n ≤ 36500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨193, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C36501 : ∀ n : ℕ, 36501 ≤ n → n ≤ 37000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37001 : ∀ n : ℕ, 37001 ≤ n → n ≤ 37500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C37501 : ∀ n : ℕ, 37501 ≤ n → n ≤ 38000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨483, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38001 : ∀ n : ℕ, 38001 ≤ n → n ≤ 38500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨327, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨209, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨151, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C38501 : ∀ n : ℕ, 38501 ≤ n → n ≤ 39000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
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
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨145, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39001 : ∀ n : ℕ, 39001 ≤ n → n ≤ 39500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C39501 : ∀ n : ℕ, 39501 ≤ n → n ≤ 40000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨169, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩

end OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H2_R1_H2_R1.H2 := by
  intro n h1 h2 x0 x1
  by_cases c30001 : n ≤ 30500
  · exact C30001 n (by omega) c30001 x0 x1
  by_cases c30501 : n ≤ 31000
  · exact C30501 n (by omega) c30501 x0 x1
  by_cases c31001 : n ≤ 31500
  · exact C31001 n (by omega) c31001 x0 x1
  by_cases c31501 : n ≤ 32000
  · exact C31501 n (by omega) c31501 x0 x1
  by_cases c32001 : n ≤ 32500
  · exact C32001 n (by omega) c32001 x0 x1
  by_cases c32501 : n ≤ 33000
  · exact C32501 n (by omega) c32501 x0 x1
  by_cases c33001 : n ≤ 33500
  · exact C33001 n (by omega) c33001 x0 x1
  by_cases c33501 : n ≤ 34000
  · exact C33501 n (by omega) c33501 x0 x1
  by_cases c34001 : n ≤ 34500
  · exact C34001 n (by omega) c34001 x0 x1
  by_cases c34501 : n ≤ 35000
  · exact C34501 n (by omega) c34501 x0 x1
  by_cases c35001 : n ≤ 35500
  · exact C35001 n (by omega) c35001 x0 x1
  by_cases c35501 : n ≤ 36000
  · exact C35501 n (by omega) c35501 x0 x1
  by_cases c36001 : n ≤ 36500
  · exact C36001 n (by omega) c36001 x0 x1
  by_cases c36501 : n ≤ 37000
  · exact C36501 n (by omega) c36501 x0 x1
  by_cases c37001 : n ≤ 37500
  · exact C37001 n (by omega) c37001 x0 x1
  by_cases c37501 : n ≤ 38000
  · exact C37501 n (by omega) c37501 x0 x1
  by_cases c38001 : n ≤ 38500
  · exact C38001 n (by omega) c38001 x0 x1
  by_cases c38501 : n ≤ 39000
  · exact C38501 n (by omega) c38501 x0 x1
  by_cases c39001 : n ≤ 39500
  · exact C39001 n (by omega) c39001 x0 x1
  exact C39501 n (by omega) h2 x0 x1
