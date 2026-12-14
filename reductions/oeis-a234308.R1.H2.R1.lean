import OMAReductions.R_oeis_a234308_R1
import Mathlib

/-
Every n with 3 < n <= 35 has the two totient twin-prime witnesses.
The leftover is every n > 35.
-/

namespace OMA.R_oeis_a234308_R1_H2_R1

private theorem at_4 :
    (∃ k : ℕ, 0 < k ∧ k < 4 ∧ (Nat.totient (k ^ 2) * Nat.totient (4 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (4 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 4 ∧ (Nat.totient j ^ 2 * Nat.totient (4 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (4 - j) + 1).Prime) := by
  exact ⟨⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_5 :
    (∃ k : ℕ, 0 < k ∧ k < 5 ∧ (Nat.totient (k ^ 2) * Nat.totient (5 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (5 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 5 ∧ (Nat.totient j ^ 2 * Nat.totient (5 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (5 - j) + 1).Prime) := by
  exact ⟨⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_6 :
    (∃ k : ℕ, 0 < k ∧ k < 6 ∧ (Nat.totient (k ^ 2) * Nat.totient (6 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (6 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 6 ∧ (Nat.totient j ^ 2 * Nat.totient (6 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (6 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_7 :
    (∃ k : ℕ, 0 < k ∧ k < 7 ∧ (Nat.totient (k ^ 2) * Nat.totient (7 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (7 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 7 ∧ (Nat.totient j ^ 2 * Nat.totient (7 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (7 - j) + 1).Prime) := by
  exact ⟨⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_8 :
    (∃ k : ℕ, 0 < k ∧ k < 8 ∧ (Nat.totient (k ^ 2) * Nat.totient (8 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (8 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 8 ∧ (Nat.totient j ^ 2 * Nat.totient (8 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (8 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_9 :
    (∃ k : ℕ, 0 < k ∧ k < 9 ∧ (Nat.totient (k ^ 2) * Nat.totient (9 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (9 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 9 ∧ (Nat.totient j ^ 2 * Nat.totient (9 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (9 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_10 :
    (∃ k : ℕ, 0 < k ∧ k < 10 ∧ (Nat.totient (k ^ 2) * Nat.totient (10 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (10 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 10 ∧ (Nat.totient j ^ 2 * Nat.totient (10 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (10 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_11 :
    (∃ k : ℕ, 0 < k ∧ k < 11 ∧ (Nat.totient (k ^ 2) * Nat.totient (11 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (11 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 11 ∧ (Nat.totient j ^ 2 * Nat.totient (11 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (11 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_12 :
    (∃ k : ℕ, 0 < k ∧ k < 12 ∧ (Nat.totient (k ^ 2) * Nat.totient (12 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (12 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 12 ∧ (Nat.totient j ^ 2 * Nat.totient (12 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (12 - j) + 1).Prime) := by
  exact ⟨⟨9, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_13 :
    (∃ k : ℕ, 0 < k ∧ k < 13 ∧ (Nat.totient (k ^ 2) * Nat.totient (13 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (13 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 13 ∧ (Nat.totient j ^ 2 * Nat.totient (13 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (13 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_14 :
    (∃ k : ℕ, 0 < k ∧ k < 14 ∧ (Nat.totient (k ^ 2) * Nat.totient (14 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (14 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 14 ∧ (Nat.totient j ^ 2 * Nat.totient (14 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (14 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_15 :
    (∃ k : ℕ, 0 < k ∧ k < 15 ∧ (Nat.totient (k ^ 2) * Nat.totient (15 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (15 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 15 ∧ (Nat.totient j ^ 2 * Nat.totient (15 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (15 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_16 :
    (∃ k : ℕ, 0 < k ∧ k < 16 ∧ (Nat.totient (k ^ 2) * Nat.totient (16 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (16 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 16 ∧ (Nat.totient j ^ 2 * Nat.totient (16 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (16 - j) + 1).Prime) := by
  exact ⟨⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_17 :
    (∃ k : ℕ, 0 < k ∧ k < 17 ∧ (Nat.totient (k ^ 2) * Nat.totient (17 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (17 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 17 ∧ (Nat.totient j ^ 2 * Nat.totient (17 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (17 - j) + 1).Prime) := by
  exact ⟨⟨8, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨14, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_18 :
    (∃ k : ℕ, 0 < k ∧ k < 18 ∧ (Nat.totient (k ^ 2) * Nat.totient (18 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (18 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 18 ∧ (Nat.totient j ^ 2 * Nat.totient (18 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (18 - j) + 1).Prime) := by
  exact ⟨⟨5, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨5, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_19 :
    (∃ k : ℕ, 0 < k ∧ k < 19 ∧ (Nat.totient (k ^ 2) * Nat.totient (19 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (19 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 19 ∧ (Nat.totient j ^ 2 * Nat.totient (19 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (19 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_20 :
    (∃ k : ℕ, 0 < k ∧ k < 20 ∧ (Nat.totient (k ^ 2) * Nat.totient (20 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (20 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 20 ∧ (Nat.totient j ^ 2 * Nat.totient (20 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (20 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_21 :
    (∃ k : ℕ, 0 < k ∧ k < 21 ∧ (Nat.totient (k ^ 2) * Nat.totient (21 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (21 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 21 ∧ (Nat.totient j ^ 2 * Nat.totient (21 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (21 - j) + 1).Prime) := by
  exact ⟨⟨15, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_22 :
    (∃ k : ℕ, 0 < k ∧ k < 22 ∧ (Nat.totient (k ^ 2) * Nat.totient (22 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (22 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 22 ∧ (Nat.totient j ^ 2 * Nat.totient (22 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (22 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_23 :
    (∃ k : ℕ, 0 < k ∧ k < 23 ∧ (Nat.totient (k ^ 2) * Nat.totient (23 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (23 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 23 ∧ (Nat.totient j ^ 2 * Nat.totient (23 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (23 - j) + 1).Prime) := by
  exact ⟨⟨6, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_24 :
    (∃ k : ℕ, 0 < k ∧ k < 24 ∧ (Nat.totient (k ^ 2) * Nat.totient (24 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (24 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 24 ∧ (Nat.totient j ^ 2 * Nat.totient (24 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (24 - j) + 1).Prime) := by
  exact ⟨⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨18, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_25 :
    (∃ k : ℕ, 0 < k ∧ k < 25 ∧ (Nat.totient (k ^ 2) * Nat.totient (25 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (25 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 25 ∧ (Nat.totient j ^ 2 * Nat.totient (25 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (25 - j) + 1).Prime) := by
  exact ⟨⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨6, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_26 :
    (∃ k : ℕ, 0 < k ∧ k < 26 ∧ (Nat.totient (k ^ 2) * Nat.totient (26 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (26 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 26 ∧ (Nat.totient j ^ 2 * Nat.totient (26 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (26 - j) + 1).Prime) := by
  exact ⟨⟨5, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨5, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_27 :
    (∃ k : ℕ, 0 < k ∧ k < 27 ∧ (Nat.totient (k ^ 2) * Nat.totient (27 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (27 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 27 ∧ (Nat.totient j ^ 2 * Nat.totient (27 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (27 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_28 :
    (∃ k : ℕ, 0 < k ∧ k < 28 ∧ (Nat.totient (k ^ 2) * Nat.totient (28 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (28 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 28 ∧ (Nat.totient j ^ 2 * Nat.totient (28 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (28 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_29 :
    (∃ k : ℕ, 0 < k ∧ k < 29 ∧ (Nat.totient (k ^ 2) * Nat.totient (29 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (29 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 29 ∧ (Nat.totient j ^ 2 * Nat.totient (29 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (29 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_30 :
    (∃ k : ℕ, 0 < k ∧ k < 30 ∧ (Nat.totient (k ^ 2) * Nat.totient (30 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (30 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 30 ∧ (Nat.totient j ^ 2 * Nat.totient (30 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (30 - j) + 1).Prime) := by
  exact ⟨⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_31 :
    (∃ k : ℕ, 0 < k ∧ k < 31 ∧ (Nat.totient (k ^ 2) * Nat.totient (31 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (31 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 31 ∧ (Nat.totient j ^ 2 * Nat.totient (31 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (31 - j) + 1).Prime) := by
  exact ⟨⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨4, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_32 :
    (∃ k : ℕ, 0 < k ∧ k < 32 ∧ (Nat.totient (k ^ 2) * Nat.totient (32 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (32 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 32 ∧ (Nat.totient j ^ 2 * Nat.totient (32 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (32 - j) + 1).Prime) := by
  exact ⟨⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨1, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_33 :
    (∃ k : ℕ, 0 < k ∧ k < 33 ∧ (Nat.totient (k ^ 2) * Nat.totient (33 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (33 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 33 ∧ (Nat.totient j ^ 2 * Nat.totient (33 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (33 - j) + 1).Prime) := by
  exact ⟨⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨2, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_34 :
    (∃ k : ℕ, 0 < k ∧ k < 34 ∧ (Nat.totient (k ^ 2) * Nat.totient (34 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (34 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 34 ∧ (Nat.totient j ^ 2 * Nat.totient (34 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (34 - j) + 1).Prime) := by
  exact ⟨⟨3, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨8, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem at_35 :
    (∃ k : ℕ, 0 < k ∧ k < 35 ∧ (Nat.totient (k ^ 2) * Nat.totient (35 - k) - 1).Prime ∧ (Nat.totient (k ^ 2) * Nat.totient (35 - k) + 1).Prime) ∧ (∃ j : ℕ, 0 < j ∧ j < 35 ∧ (Nat.totient j ^ 2 * Nat.totient (35 - j) - 1).Prime ∧ (Nat.totient j ^ 2 * Nat.totient (35 - j) + 1).Prime) := by
  exact ⟨⟨4, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩,
    ⟨7, by decide, by decide,
      by set_option maxRecDepth 20000 in decide,
      by set_option maxRecDepth 20000 in decide⟩⟩

private theorem block_4_15 (n : ℕ) (hlo : 4 ≤ n) (hhi : n ≤ 15) :
    (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
        (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
        (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime) := by
  interval_cases n
  · exact at_4
  · exact at_5
  · exact at_6
  · exact at_7
  · exact at_8
  · exact at_9
  · exact at_10
  · exact at_11
  · exact at_12
  · exact at_13
  · exact at_14
  · exact at_15

private theorem block_16_27 (n : ℕ) (hlo : 16 ≤ n) (hhi : n ≤ 27) :
    (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
        (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
        (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime) := by
  interval_cases n
  · exact at_16
  · exact at_17
  · exact at_18
  · exact at_19
  · exact at_20
  · exact at_21
  · exact at_22
  · exact at_23
  · exact at_24
  · exact at_25
  · exact at_26
  · exact at_27

private theorem block_28_35 (n : ℕ) (hlo : 28 ≤ n) (hhi : n ≤ 35) :
    (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
        (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
        (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime) := by
  interval_cases n
  · exact at_28
  · exact at_29
  · exact at_30
  · exact at_31
  · exact at_32
  · exact at_33
  · exact at_34
  · exact at_35

private theorem band (n : ℕ) (hgt : 3 < n) (hle : n ≤ 35) :
    (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
        (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
        (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime) := by
  have h4 : 4 ≤ n := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge n 16 with h16 | h16
  · exact block_4_15 n h4 (Nat.lt_succ_iff.mp h16)
  rcases Nat.lt_or_ge n 28 with h28 | h28
  · exact block_16_27 n h16 (Nat.lt_succ_iff.mp h28)
  exact block_28_35 n h28 hle

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 35 →
  (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
      (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
      (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 35 < n →
  (∃ k : ℕ, 0 < k ∧ k < n ∧ (Nat.totient (k ^ 2) * Nat.totient (n - k) - 1).Prime ∧
      (Nat.totient (k ^ 2) * Nat.totient (n - k) + 1).Prime) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.totient j ^ 2 * Nat.totient (n - j) - 1).Prime ∧
      (Nat.totient j ^ 2 * Nat.totient (n - j) + 1).Prime)

theorem H1_holds : H1 := by
  intro n hgt hle
  exact band n hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 35
  · exact h1 n hn hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a234308_R1_H2_R1
