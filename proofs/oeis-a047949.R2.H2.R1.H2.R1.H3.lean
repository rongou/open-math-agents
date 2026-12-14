import OMAReductions.R_oeis_a047949_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C40001 : ∀ n : ℕ, 40001 ≤ n → n ≤ 40500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨621, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨137, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨245, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨405, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨435, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C40501 : ∀ n : ℕ, 40501 ≤ n → n ≤ 41000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨309, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C41001 : ∀ n : ℕ, 41001 ≤ n → n ≤ 41500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨219, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C41501 : ∀ n : ℕ, 41501 ≤ n → n ≤ 42000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C42001 : ∀ n : ℕ, 42001 ≤ n → n ≤ 42500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C42501 : ∀ n : ℕ, 42501 ≤ n → n ≤ 43000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C43001 : ∀ n : ℕ, 43001 ≤ n → n ≤ 43500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨139, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨155, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨357, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨369, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨303, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨363, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨185, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C43501 : ∀ n : ℕ, 43501 ≤ n → n ≤ 44000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨103, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C44001 : ∀ n : ℕ, 44001 ≤ n → n ≤ 44500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨145, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C44501 : ∀ n : ℕ, 44501 ≤ n → n ≤ 45000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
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
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨393, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨525, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨477, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨217, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C45001 : ∀ n : ℕ, 45001 ≤ n → n ≤ 45500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨175, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨167, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C45501 : ∀ n : ℕ, 45501 ≤ n → n ≤ 46000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨315, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨393, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨333, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨97, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C46001 : ∀ n : ℕ, 46001 ≤ n → n ≤ 46500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨321, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨279, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨149, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨285, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨237, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C46501 : ∀ n : ℕ, 46501 ≤ n → n ≤ 47000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨411, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨145, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨113, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨143, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C47001 : ∀ n : ℕ, 47001 ≤ n → n ≤ 47500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨453, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨339, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨109, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C47501 : ∀ n : ℕ, 47501 ≤ n → n ≤ 48000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨91, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨173, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C48001 : ∀ n : ℕ, 48001 ≤ n → n ≤ 48500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨101, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨115, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨177, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨255, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨89, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨225, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨107, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨119, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨189, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C48501 : ∀ n : ℕ, 48501 ≤ n → n ≤ 49000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨73, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨159, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨183, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨273, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨171, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨249, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨125, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C49001 : ∀ n : ℕ, 49001 ≤ n → n ≤ 49500 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨61, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨79, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨141, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨77, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨85, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨49, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨291, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C49501 : ∀ n : ℕ, 49501 ≤ n → n ≤ 50000 → 2 ≤ n → Even n → 
    ∃ m : ℕ, m ≤ n ∧ Nat.Prime (n - m) ∧ Nat.Prime (n + m) := by
  intro n h1 h2 x0 x1
  interval_cases n
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨231, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨117, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨93, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨43, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨261, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨95, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨99, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨213, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨129, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨53, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨243, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨147, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨283, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨59, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨207, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨65, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨153, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨111, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨267, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨165, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨87, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨297, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨201, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨69, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨19, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨121, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨31, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨23, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨105, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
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
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨5, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨195, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨15, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨133, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨75, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨9, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨7, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨81, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨35, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨135, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨27, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨25, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨51, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨21, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨41, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨39, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨63, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨47, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨45, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨33, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨1, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨57, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨55, by norm_num, by norm_num, by norm_num⟩
  · exact absurd x1 (by decide)
  · exact ⟨123, by norm_num, by norm_num, by norm_num⟩

end OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a047949_R2_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a047949_R2_H2_R1_H2_R1.H3 := by
  intro n h1 h2 x0 x1
  by_cases c40001 : n ≤ 40500
  · exact C40001 n (by omega) c40001 x0 x1
  by_cases c40501 : n ≤ 41000
  · exact C40501 n (by omega) c40501 x0 x1
  by_cases c41001 : n ≤ 41500
  · exact C41001 n (by omega) c41001 x0 x1
  by_cases c41501 : n ≤ 42000
  · exact C41501 n (by omega) c41501 x0 x1
  by_cases c42001 : n ≤ 42500
  · exact C42001 n (by omega) c42001 x0 x1
  by_cases c42501 : n ≤ 43000
  · exact C42501 n (by omega) c42501 x0 x1
  by_cases c43001 : n ≤ 43500
  · exact C43001 n (by omega) c43001 x0 x1
  by_cases c43501 : n ≤ 44000
  · exact C43501 n (by omega) c43501 x0 x1
  by_cases c44001 : n ≤ 44500
  · exact C44001 n (by omega) c44001 x0 x1
  by_cases c44501 : n ≤ 45000
  · exact C44501 n (by omega) c44501 x0 x1
  by_cases c45001 : n ≤ 45500
  · exact C45001 n (by omega) c45001 x0 x1
  by_cases c45501 : n ≤ 46000
  · exact C45501 n (by omega) c45501 x0 x1
  by_cases c46001 : n ≤ 46500
  · exact C46001 n (by omega) c46001 x0 x1
  by_cases c46501 : n ≤ 47000
  · exact C46501 n (by omega) c46501 x0 x1
  by_cases c47001 : n ≤ 47500
  · exact C47001 n (by omega) c47001 x0 x1
  by_cases c47501 : n ≤ 48000
  · exact C47501 n (by omega) c47501 x0 x1
  by_cases c48001 : n ≤ 48500
  · exact C48001 n (by omega) c48001 x0 x1
  by_cases c48501 : n ≤ 49000
  · exact C48501 n (by omega) c48501 x0 x1
  by_cases c49001 : n ≤ 49500
  · exact C49001 n (by omega) c49001 x0 x1
  exact C49501 n (by omega) h2 x0 x1
