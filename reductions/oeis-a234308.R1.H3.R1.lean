import OMAReductions.R_oeis_a234308_R1
import Mathlib

/-
Every n with 9 < n <= 60, except 14, has the two totient-distance prime witnesses.
The leftover is every n > 60, except 14.
-/

namespace OMA.R_oeis_a234308_R1_H3_R1

private theorem at_10 :
    (∃ k q : ℕ, 0 < k ∧ k < 10 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (10 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 10 ∧ (Nat.dist (Nat.totient j) (Nat.totient (10 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (10 - j)) + 1).Prime) := by
  exact ⟨⟨3, 2, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_11 :
    (∃ k q : ℕ, 0 < k ∧ k < 11 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (11 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 11 ∧ (Nat.dist (Nat.totient j) (Nat.totient (11 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (11 - j)) + 1).Prime) := by
  exact ⟨⟨4, 2, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_12 :
    (∃ k q : ℕ, 0 < k ∧ k < 12 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (12 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 12 ∧ (Nat.dist (Nat.totient j) (Nat.totient (12 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (12 - j)) + 1).Prime) := by
  exact ⟨⟨3, 2, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_13 :
    (∃ k q : ℕ, 0 < k ∧ k < 13 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (13 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 13 ∧ (Nat.dist (Nat.totient j) (Nat.totient (13 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (13 - j)) + 1).Prime) := by
  exact ⟨⟨4, 2, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_15 :
    (∃ k q : ℕ, 0 < k ∧ k < 15 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (15 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 15 ∧ (Nat.dist (Nat.totient j) (Nat.totient (15 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (15 - j)) + 1).Prime) := by
  exact ⟨⟨6, 2, by decide, by decide, by decide, by decide⟩,
    ⟨6, by decide, by decide, by decide, by decide⟩⟩

private theorem at_16 :
    (∃ k q : ℕ, 0 < k ∧ k < 16 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (16 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 16 ∧ (Nat.dist (Nat.totient j) (Nat.totient (16 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (16 - j)) + 1).Prime) := by
  exact ⟨⟨3, 5, by decide, by decide, by decide, by decide⟩,
    ⟨5, by decide, by decide, by decide, by decide⟩⟩

private theorem at_17 :
    (∃ k q : ℕ, 0 < k ∧ k < 17 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (17 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 17 ∧ (Nat.dist (Nat.totient j) (Nat.totient (17 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (17 - j)) + 1).Prime) := by
  exact ⟨⟨3, 2, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_18 :
    (∃ k q : ℕ, 0 < k ∧ k < 18 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (18 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 18 ∧ (Nat.dist (Nat.totient j) (Nat.totient (18 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (18 - j)) + 1).Prime) := by
  exact ⟨⟨3, 3, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_19 :
    (∃ k q : ℕ, 0 < k ∧ k < 19 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (19 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 19 ∧ (Nat.dist (Nat.totient j) (Nat.totient (19 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (19 - j)) + 1).Prime) := by
  exact ⟨⟨3, 3, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_20 :
    (∃ k q : ℕ, 0 < k ∧ k < 20 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (20 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 20 ∧ (Nat.dist (Nat.totient j) (Nat.totient (20 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (20 - j)) + 1).Prime) := by
  exact ⟨⟨3, 7, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_21 :
    (∃ k q : ℕ, 0 < k ∧ k < 21 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (21 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 21 ∧ (Nat.dist (Nat.totient j) (Nat.totient (21 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (21 - j)) + 1).Prime) := by
  exact ⟨⟨3, 2, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_22 :
    (∃ k q : ℕ, 0 < k ∧ k < 22 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (22 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 22 ∧ (Nat.dist (Nat.totient j) (Nat.totient (22 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (22 - j)) + 1).Prime) := by
  exact ⟨⟨4, 2, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_23 :
    (∃ k q : ℕ, 0 < k ∧ k < 23 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (23 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 23 ∧ (Nat.dist (Nat.totient j) (Nat.totient (23 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (23 - j)) + 1).Prime) := by
  exact ⟨⟨3, 3, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_24 :
    (∃ k q : ℕ, 0 < k ∧ k < 24 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (24 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 24 ∧ (Nat.dist (Nat.totient j) (Nat.totient (24 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (24 - j)) + 1).Prime) := by
  exact ⟨⟨3, 5, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_25 :
    (∃ k q : ℕ, 0 < k ∧ k < 25 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (25 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 25 ∧ (Nat.dist (Nat.totient j) (Nat.totient (25 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (25 - j)) + 1).Prime) := by
  exact ⟨⟨4, 5, by decide, by decide, by decide, by decide⟩,
    ⟨5, by decide, by decide, by decide, by decide⟩⟩

private theorem at_26 :
    (∃ k q : ℕ, 0 < k ∧ k < 26 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (26 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 26 ∧ (Nat.dist (Nat.totient j) (Nat.totient (26 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (26 - j)) + 1).Prime) := by
  exact ⟨⟨6, 3, by decide, by decide, by decide, by decide⟩,
    ⟨6, by decide, by decide, by decide, by decide⟩⟩

private theorem at_27 :
    (∃ k q : ℕ, 0 < k ∧ k < 27 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (27 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 27 ∧ (Nat.dist (Nat.totient j) (Nat.totient (27 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (27 - j)) + 1).Prime) := by
  exact ⟨⟨3, 3, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_28 :
    (∃ k q : ℕ, 0 < k ∧ k < 28 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (28 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 28 ∧ (Nat.dist (Nat.totient j) (Nat.totient (28 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (28 - j)) + 1).Prime) := by
  exact ⟨⟨4, 3, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_29 :
    (∃ k q : ℕ, 0 < k ∧ k < 29 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (29 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 29 ∧ (Nat.dist (Nat.totient j) (Nat.totient (29 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (29 - j)) + 1).Prime) := by
  exact ⟨⟨3, 5, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_30 :
    (∃ k q : ℕ, 0 < k ∧ k < 30 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (30 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 30 ∧ (Nat.dist (Nat.totient j) (Nat.totient (30 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (30 - j)) + 1).Prime) := by
  exact ⟨⟨4, 5, by decide, by decide, by decide, by decide⟩,
    ⟨6, by decide, by decide, by decide, by decide⟩⟩

private theorem at_31 :
    (∃ k q : ℕ, 0 < k ∧ k < 31 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (31 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 31 ∧ (Nat.dist (Nat.totient j) (Nat.totient (31 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (31 - j)) + 1).Prime) := by
  exact ⟨⟨3, 5, by decide, by decide, by decide, by decide⟩,
    ⟨6, by decide, by decide, by decide, by decide⟩⟩

private theorem at_32 :
    (∃ k q : ℕ, 0 < k ∧ k < 32 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (32 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 32 ∧ (Nat.dist (Nat.totient j) (Nat.totient (32 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (32 - j)) + 1).Prime) := by
  exact ⟨⟨3, 13, by decide, by decide, by decide, by decide⟩,
    ⟨8, by decide, by decide, by decide, by decide⟩⟩

private theorem at_33 :
    (∃ k q : ℕ, 0 < k ∧ k < 33 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (33 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 33 ∧ (Nat.dist (Nat.totient j) (Nat.totient (33 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (33 - j)) + 1).Prime) := by
  exact ⟨⟨3, 3, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_34 :
    (∃ k q : ℕ, 0 < k ∧ k < 34 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (34 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 34 ∧ (Nat.dist (Nat.totient j) (Nat.totient (34 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (34 - j)) + 1).Prime) := by
  exact ⟨⟨4, 3, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_35 :
    (∃ k q : ℕ, 0 < k ∧ k < 35 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (35 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 35 ∧ (Nat.dist (Nat.totient j) (Nat.totient (35 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (35 - j)) + 1).Prime) := by
  exact ⟨⟨3, 7, by decide, by decide, by decide, by decide⟩,
    ⟨5, by decide, by decide, by decide, by decide⟩⟩

private theorem at_36 :
    (∃ k q : ℕ, 0 < k ∧ k < 36 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (36 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 36 ∧ (Nat.dist (Nat.totient j) (Nat.totient (36 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (36 - j)) + 1).Prime) := by
  exact ⟨⟨4, 7, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_37 :
    (∃ k q : ℕ, 0 < k ∧ k < 37 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (37 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 37 ∧ (Nat.dist (Nat.totient j) (Nat.totient (37 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (37 - j)) + 1).Prime) := by
  exact ⟨⟨3, 7, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_38 :
    (∃ k q : ℕ, 0 < k ∧ k < 38 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (38 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 38 ∧ (Nat.dist (Nat.totient j) (Nat.totient (38 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (38 - j)) + 1).Prime) := by
  exact ⟨⟨3, 11, by decide, by decide, by decide, by decide⟩,
    ⟨8, by decide, by decide, by decide, by decide⟩⟩

private theorem at_39 :
    (∃ k q : ℕ, 0 < k ∧ k < 39 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (39 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 39 ∧ (Nat.dist (Nat.totient j) (Nat.totient (39 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (39 - j)) + 1).Prime) := by
  exact ⟨⟨3, 5, by decide, by decide, by decide, by decide⟩,
    ⟨5, by decide, by decide, by decide, by decide⟩⟩

private theorem at_40 :
    (∃ k q : ℕ, 0 < k ∧ k < 40 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (40 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 40 ∧ (Nat.dist (Nat.totient j) (Nat.totient (40 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (40 - j)) + 1).Prime) := by
  exact ⟨⟨3, 17, by decide, by decide, by decide, by decide⟩,
    ⟨8, by decide, by decide, by decide, by decide⟩⟩

private theorem at_41 :
    (∃ k q : ℕ, 0 < k ∧ k < 41 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (41 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 41 ∧ (Nat.dist (Nat.totient j) (Nat.totient (41 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (41 - j)) + 1).Prime) := by
  exact ⟨⟨4, 17, by decide, by decide, by decide, by decide⟩,
    ⟨14, by decide, by decide, by decide, by decide⟩⟩

private theorem at_42 :
    (∃ k q : ℕ, 0 < k ∧ k < 42 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (42 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 42 ∧ (Nat.dist (Nat.totient j) (Nat.totient (42 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (42 - j)) + 1).Prime) := by
  exact ⟨⟨3, 11, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩⟩

private theorem at_43 :
    (∃ k q : ℕ, 0 < k ∧ k < 43 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (43 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 43 ∧ (Nat.dist (Nat.totient j) (Nat.totient (43 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (43 - j)) + 1).Prime) := by
  exact ⟨⟨3, 7, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩⟩

private theorem at_44 :
    (∃ k q : ℕ, 0 < k ∧ k < 44 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (44 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 44 ∧ (Nat.dist (Nat.totient j) (Nat.totient (44 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (44 - j)) + 1).Prime) := by
  exact ⟨⟨3, 19, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩⟩

private theorem at_45 :
    (∃ k q : ℕ, 0 < k ∧ k < 45 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (45 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 45 ∧ (Nat.dist (Nat.totient j) (Nat.totient (45 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (45 - j)) + 1).Prime) := by
  exact ⟨⟨3, 5, by decide, by decide, by decide, by decide⟩,
    ⟨5, by decide, by decide, by decide, by decide⟩⟩

private theorem at_46 :
    (∃ k q : ℕ, 0 < k ∧ k < 46 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (46 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 46 ∧ (Nat.dist (Nat.totient j) (Nat.totient (46 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (46 - j)) + 1).Prime) := by
  exact ⟨⟨4, 5, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩⟩

private theorem at_47 :
    (∃ k q : ℕ, 0 < k ∧ k < 47 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (47 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 47 ∧ (Nat.dist (Nat.totient j) (Nat.totient (47 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (47 - j)) + 1).Prime) := by
  exact ⟨⟨6, 19, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_48 :
    (∃ k q : ℕ, 0 < k ∧ k < 48 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (48 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 48 ∧ (Nat.dist (Nat.totient j) (Nat.totient (48 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (48 - j)) + 1).Prime) := by
  exact ⟨⟨3, 11, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_49 :
    (∃ k q : ℕ, 0 < k ∧ k < 49 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (49 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 49 ∧ (Nat.dist (Nat.totient j) (Nat.totient (49 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (49 - j)) + 1).Prime) := by
  exact ⟨⟨4, 11, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩⟩

private theorem at_50 :
    (∃ k q : ℕ, 0 < k ∧ k < 50 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (50 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 50 ∧ (Nat.dist (Nat.totient j) (Nat.totient (50 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (50 - j)) + 1).Prime) := by
  exact ⟨⟨9, 17, by decide, by decide, by decide, by decide⟩,
    ⟨6, by decide, by decide, by decide, by decide⟩⟩

private theorem at_51 :
    (∃ k q : ℕ, 0 < k ∧ k < 51 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (51 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 51 ∧ (Nat.dist (Nat.totient j) (Nat.totient (51 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (51 - j)) + 1).Prime) := by
  exact ⟨⟨3, 7, by decide, by decide, by decide, by decide⟩,
    ⟨5, by decide, by decide, by decide, by decide⟩⟩

private theorem at_52 :
    (∃ k q : ℕ, 0 < k ∧ k < 52 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (52 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 52 ∧ (Nat.dist (Nat.totient j) (Nat.totient (52 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (52 - j)) + 1).Prime) := by
  exact ⟨⟨4, 7, by decide, by decide, by decide, by decide⟩,
    ⟨5, by decide, by decide, by decide, by decide⟩⟩

private theorem at_53 :
    (∃ k q : ℕ, 0 < k ∧ k < 53 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (53 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 53 ∧ (Nat.dist (Nat.totient j) (Nat.totient (53 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (53 - j)) + 1).Prime) := by
  exact ⟨⟨9, 7, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_54 :
    (∃ k q : ℕ, 0 < k ∧ k < 54 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (54 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 54 ∧ (Nat.dist (Nat.totient j) (Nat.totient (54 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (54 - j)) + 1).Prime) := by
  exact ⟨⟨5, 19, by decide, by decide, by decide, by decide⟩,
    ⟨3, by decide, by decide, by decide, by decide⟩⟩

private theorem at_55 :
    (∃ k q : ℕ, 0 < k ∧ k < 55 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (55 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 55 ∧ (Nat.dist (Nat.totient j) (Nat.totient (55 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (55 - j)) + 1).Prime) := by
  exact ⟨⟨3, 11, by decide, by decide, by decide, by decide⟩,
    ⟨4, by decide, by decide, by decide, by decide⟩⟩

private theorem at_56 :
    (∃ k q : ℕ, 0 < k ∧ k < 56 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (56 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 56 ∧ (Nat.dist (Nat.totient j) (Nat.totient (56 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (56 - j)) + 1).Prime) := by
  exact ⟨⟨4, 11, by decide, by decide, by decide, by decide⟩,
    ⟨6, by decide, by decide, by decide, by decide⟩⟩

private theorem at_57 :
    (∃ k q : ℕ, 0 < k ∧ k < 57 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (57 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 57 ∧ (Nat.dist (Nat.totient j) (Nat.totient (57 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (57 - j)) + 1).Prime) := by
  exact ⟨⟨7, 7, by decide, by decide, by decide, by decide⟩,
    ⟨6, by decide, by decide, by decide, by decide⟩⟩

private theorem at_58 :
    (∃ k q : ℕ, 0 < k ∧ k < 58 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (58 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 58 ∧ (Nat.dist (Nat.totient j) (Nat.totient (58 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (58 - j)) + 1).Prime) := by
  exact ⟨⟨3, 19, by decide, by decide, by decide, by decide⟩,
    ⟨10, by decide, by decide, by decide, by decide⟩⟩

private theorem at_59 :
    (∃ k q : ℕ, 0 < k ∧ k < 59 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (59 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 59 ∧ (Nat.dist (Nat.totient j) (Nat.totient (59 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (59 - j)) + 1).Prime) := by
  exact ⟨⟨3, 11, by decide, by decide, by decide, by decide⟩,
    ⟨7, by decide, by decide, by decide, by decide⟩⟩

private theorem at_60 :
    (∃ k q : ℕ, 0 < k ∧ k < 60 ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (60 - k)) = 2 * q) ∧ (∃ j : ℕ, 0 < j ∧ j < 60 ∧ (Nat.dist (Nat.totient j) (Nat.totient (60 - j)) - 1).Prime ∧ (Nat.dist (Nat.totient j) (Nat.totient (60 - j)) + 1).Prime) := by
  exact ⟨⟨3, 17, by decide, by decide, by decide, by decide⟩,
    ⟨12, by decide, by decide, by decide, by decide⟩⟩

private theorem block_10_24 (n : ℕ) (hlo : 10 ≤ n) (hhi : n ≤ 24) (hne : n ≠ 14) :
    (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
        (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime) := by
  interval_cases n
  · exact at_10
  · exact at_11
  · exact at_12
  · exact at_13
  · exact (hne rfl).elim
  · exact at_15
  · exact at_16
  · exact at_17
  · exact at_18
  · exact at_19
  · exact at_20
  · exact at_21
  · exact at_22
  · exact at_23
  · exact at_24

private theorem block_25_39 (n : ℕ) (hlo : 25 ≤ n) (hhi : n ≤ 39) (hne : n ≠ 14) :
    (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
        (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime) := by
  interval_cases n
  · exact at_25
  · exact at_26
  · exact at_27
  · exact at_28
  · exact at_29
  · exact at_30
  · exact at_31
  · exact at_32
  · exact at_33
  · exact at_34
  · exact at_35
  · exact at_36
  · exact at_37
  · exact at_38
  · exact at_39

private theorem block_40_54 (n : ℕ) (hlo : 40 ≤ n) (hhi : n ≤ 54) (hne : n ≠ 14) :
    (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
        (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime) := by
  interval_cases n
  · exact at_40
  · exact at_41
  · exact at_42
  · exact at_43
  · exact at_44
  · exact at_45
  · exact at_46
  · exact at_47
  · exact at_48
  · exact at_49
  · exact at_50
  · exact at_51
  · exact at_52
  · exact at_53
  · exact at_54

private theorem block_55_60 (n : ℕ) (hlo : 55 ≤ n) (hhi : n ≤ 60) (hne : n ≠ 14) :
    (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
        (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime) := by
  interval_cases n
  · exact at_55
  · exact at_56
  · exact at_57
  · exact at_58
  · exact at_59
  · exact at_60

private theorem band (n : ℕ) (hgt : 9 < n) (hle : n ≤ 60) (hne : n ≠ 14) :
    (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
      (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
        (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime) := by
  have h10 : 10 ≤ n := Nat.succ_le_of_lt hgt
  rcases Nat.lt_or_ge n 25 with h25 | h25
  · exact block_10_24 n h10 (Nat.lt_succ_iff.mp h25) hne
  rcases Nat.lt_or_ge n 40 with h40 | h40
  · exact block_25_39 n h25 (Nat.lt_succ_iff.mp h40) hne
  rcases Nat.lt_or_ge n 55 with h55 | h55
  · exact block_40_54 n h40 (Nat.lt_succ_iff.mp h55) hne
  exact block_55_60 n h55 hle hne

def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n ≤ 60 → n ≠ 14 →
  (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
      (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 60 < n → n ≠ 14 →
  (∃ k q : ℕ, 0 < k ∧ k < n ∧ q.Prime ∧ Nat.dist (Nat.totient k) (Nat.totient (n - k)) = 2 * q) ∧
    (∃ j : ℕ, 0 < j ∧ j < n ∧ (Nat.dist (Nat.totient j) (Nat.totient (n - j)) - 1).Prime ∧
      (Nat.dist (Nat.totient j) (Nat.totient (n - j)) + 1).Prime)

theorem H1_holds : H1 := by
  intro n hgt hle hne
  exact band n hgt hle hne

theorem main : H1 → H2 → OMA.R_oeis_a234308_R1.H3 := by
  intro h1 h2 n hn hne
  by_cases hle : n ≤ 60
  · exact h1 n hn hle hne
  · exact h2 n (Nat.lt_of_not_ge hle) hne

end OMA.R_oeis_a234308_R1_H3_R1
