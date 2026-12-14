import OMAReductions.R_oeis_a071636_R1_H2_R1
import Mathlib

/-
  Every k with 13 ≤ k ≤ 162 has a witness a for either prime pattern.
  The leftover is every k > 162.
-/

namespace OMA.R_oeis_a071636_R1_H2_R1_H1_R1

private theorem exists_13 : ∃ a : ℕ, (a ≤ 13 ∧ (24 * a + 1).Prime ∧ (24 * (13 - a) + 5).Prime) ∨ (a < 13 ∧ (24 * a + 17).Prime ∧ (24 * (13 - a - 1) + 13).Prime) :=
  ⟨13, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_14 : ∃ a : ℕ, (a ≤ 14 ∧ (24 * a + 1).Prime ∧ (24 * (14 - a) + 5).Prime) ∨ (a < 14 ∧ (24 * a + 17).Prime ∧ (24 * (14 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_15 : ∃ a : ℕ, (a ≤ 15 ∧ (24 * a + 1).Prime ∧ (24 * (15 - a) + 5).Prime) ∨ (a < 15 ∧ (24 * a + 17).Prime ∧ (24 * (15 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_16 : ∃ a : ℕ, (a ≤ 16 ∧ (24 * a + 1).Prime ∧ (24 * (16 - a) + 5).Prime) ∨ (a < 16 ∧ (24 * a + 17).Prime ∧ (24 * (16 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_17 : ∃ a : ℕ, (a ≤ 17 ∧ (24 * a + 1).Prime ∧ (24 * (17 - a) + 5).Prime) ∨ (a < 17 ∧ (24 * a + 17).Prime ∧ (24 * (17 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_18 : ∃ a : ℕ, (a ≤ 18 ∧ (24 * a + 1).Prime ∧ (24 * (18 - a) + 5).Prime) ∨ (a < 18 ∧ (24 * a + 17).Prime ∧ (24 * (18 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_19 : ∃ a : ℕ, (a ≤ 19 ∧ (24 * a + 1).Prime ∧ (24 * (19 - a) + 5).Prime) ∨ (a < 19 ∧ (24 * a + 17).Prime ∧ (24 * (19 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_20 : ∃ a : ℕ, (a ≤ 20 ∧ (24 * a + 1).Prime ∧ (24 * (20 - a) + 5).Prime) ∨ (a < 20 ∧ (24 * a + 17).Prime ∧ (24 * (20 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_21 : ∃ a : ℕ, (a ≤ 21 ∧ (24 * a + 1).Prime ∧ (24 * (21 - a) + 5).Prime) ∨ (a < 21 ∧ (24 * a + 17).Prime ∧ (24 * (21 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_22 : ∃ a : ℕ, (a ≤ 22 ∧ (24 * a + 1).Prime ∧ (24 * (22 - a) + 5).Prime) ∨ (a < 22 ∧ (24 * a + 17).Prime ∧ (24 * (22 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_23 : ∃ a : ℕ, (a ≤ 23 ∧ (24 * a + 1).Prime ∧ (24 * (23 - a) + 5).Prime) ∨ (a < 23 ∧ (24 * a + 17).Prime ∧ (24 * (23 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_24 : ∃ a : ℕ, (a ≤ 24 ∧ (24 * a + 1).Prime ∧ (24 * (24 - a) + 5).Prime) ∨ (a < 24 ∧ (24 * a + 17).Prime ∧ (24 * (24 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_25 : ∃ a : ℕ, (a ≤ 25 ∧ (24 * a + 1).Prime ∧ (24 * (25 - a) + 5).Prime) ∨ (a < 25 ∧ (24 * a + 17).Prime ∧ (24 * (25 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_26 : ∃ a : ℕ, (a ≤ 26 ∧ (24 * a + 1).Prime ∧ (24 * (26 - a) + 5).Prime) ∨ (a < 26 ∧ (24 * a + 17).Prime ∧ (24 * (26 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_27 : ∃ a : ℕ, (a ≤ 27 ∧ (24 * a + 1).Prime ∧ (24 * (27 - a) + 5).Prime) ∨ (a < 27 ∧ (24 * a + 17).Prime ∧ (24 * (27 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_28 : ∃ a : ℕ, (a ≤ 28 ∧ (24 * a + 1).Prime ∧ (24 * (28 - a) + 5).Prime) ∨ (a < 28 ∧ (24 * a + 17).Prime ∧ (24 * (28 - a - 1) + 13).Prime) :=
  ⟨17, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_29 : ∃ a : ℕ, (a ≤ 29 ∧ (24 * a + 1).Prime ∧ (24 * (29 - a) + 5).Prime) ∨ (a < 29 ∧ (24 * a + 17).Prime ∧ (24 * (29 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_30 : ∃ a : ℕ, (a ≤ 30 ∧ (24 * a + 1).Prime ∧ (24 * (30 - a) + 5).Prime) ∨ (a < 30 ∧ (24 * a + 17).Prime ∧ (24 * (30 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_31 : ∃ a : ℕ, (a ≤ 31 ∧ (24 * a + 1).Prime ∧ (24 * (31 - a) + 5).Prime) ∨ (a < 31 ∧ (24 * a + 17).Prime ∧ (24 * (31 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_32 : ∃ a : ℕ, (a ≤ 32 ∧ (24 * a + 1).Prime ∧ (24 * (32 - a) + 5).Prime) ∨ (a < 32 ∧ (24 * a + 17).Prime ∧ (24 * (32 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_33 : ∃ a : ℕ, (a ≤ 33 ∧ (24 * a + 1).Prime ∧ (24 * (33 - a) + 5).Prime) ∨ (a < 33 ∧ (24 * a + 17).Prime ∧ (24 * (33 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_34 : ∃ a : ℕ, (a ≤ 34 ∧ (24 * a + 1).Prime ∧ (24 * (34 - a) + 5).Prime) ∨ (a < 34 ∧ (24 * a + 17).Prime ∧ (24 * (34 - a - 1) + 13).Prime) :=
  ⟨13, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_35 : ∃ a : ℕ, (a ≤ 35 ∧ (24 * a + 1).Prime ∧ (24 * (35 - a) + 5).Prime) ∨ (a < 35 ∧ (24 * a + 17).Prime ∧ (24 * (35 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_36 : ∃ a : ℕ, (a ≤ 36 ∧ (24 * a + 1).Prime ∧ (24 * (36 - a) + 5).Prime) ∨ (a < 36 ∧ (24 * a + 17).Prime ∧ (24 * (36 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_37 : ∃ a : ℕ, (a ≤ 37 ∧ (24 * a + 1).Prime ∧ (24 * (37 - a) + 5).Prime) ∨ (a < 37 ∧ (24 * a + 17).Prime ∧ (24 * (37 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_38 : ∃ a : ℕ, (a ≤ 38 ∧ (24 * a + 1).Prime ∧ (24 * (38 - a) + 5).Prime) ∨ (a < 38 ∧ (24 * a + 17).Prime ∧ (24 * (38 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_39 : ∃ a : ℕ, (a ≤ 39 ∧ (24 * a + 1).Prime ∧ (24 * (39 - a) + 5).Prime) ∨ (a < 39 ∧ (24 * a + 17).Prime ∧ (24 * (39 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_40 : ∃ a : ℕ, (a ≤ 40 ∧ (24 * a + 1).Prime ∧ (24 * (40 - a) + 5).Prime) ∨ (a < 40 ∧ (24 * a + 17).Prime ∧ (24 * (40 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_41 : ∃ a : ℕ, (a ≤ 41 ∧ (24 * a + 1).Prime ∧ (24 * (41 - a) + 5).Prime) ∨ (a < 41 ∧ (24 * a + 17).Prime ∧ (24 * (41 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_42 : ∃ a : ℕ, (a ≤ 42 ∧ (24 * a + 1).Prime ∧ (24 * (42 - a) + 5).Prime) ∨ (a < 42 ∧ (24 * a + 17).Prime ∧ (24 * (42 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_43 : ∃ a : ℕ, (a ≤ 43 ∧ (24 * a + 1).Prime ∧ (24 * (43 - a) + 5).Prime) ∨ (a < 43 ∧ (24 * a + 17).Prime ∧ (24 * (43 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_44 : ∃ a : ℕ, (a ≤ 44 ∧ (24 * a + 1).Prime ∧ (24 * (44 - a) + 5).Prime) ∨ (a < 44 ∧ (24 * a + 17).Prime ∧ (24 * (44 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_45 : ∃ a : ℕ, (a ≤ 45 ∧ (24 * a + 1).Prime ∧ (24 * (45 - a) + 5).Prime) ∨ (a < 45 ∧ (24 * a + 17).Prime ∧ (24 * (45 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_46 : ∃ a : ℕ, (a ≤ 46 ∧ (24 * a + 1).Prime ∧ (24 * (46 - a) + 5).Prime) ∨ (a < 46 ∧ (24 * a + 17).Prime ∧ (24 * (46 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_47 : ∃ a : ℕ, (a ≤ 47 ∧ (24 * a + 1).Prime ∧ (24 * (47 - a) + 5).Prime) ∨ (a < 47 ∧ (24 * a + 17).Prime ∧ (24 * (47 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_48 : ∃ a : ℕ, (a ≤ 48 ∧ (24 * a + 1).Prime ∧ (24 * (48 - a) + 5).Prime) ∨ (a < 48 ∧ (24 * a + 17).Prime ∧ (24 * (48 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_49 : ∃ a : ℕ, (a ≤ 49 ∧ (24 * a + 1).Prime ∧ (24 * (49 - a) + 5).Prime) ∨ (a < 49 ∧ (24 * a + 17).Prime ∧ (24 * (49 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_50 : ∃ a : ℕ, (a ≤ 50 ∧ (24 * a + 1).Prime ∧ (24 * (50 - a) + 5).Prime) ∨ (a < 50 ∧ (24 * a + 17).Prime ∧ (24 * (50 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_51 : ∃ a : ℕ, (a ≤ 51 ∧ (24 * a + 1).Prime ∧ (24 * (51 - a) + 5).Prime) ∨ (a < 51 ∧ (24 * a + 17).Prime ∧ (24 * (51 - a - 1) + 13).Prime) :=
  ⟨17, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_52 : ∃ a : ℕ, (a ≤ 52 ∧ (24 * a + 1).Prime ∧ (24 * (52 - a) + 5).Prime) ∨ (a < 52 ∧ (24 * a + 17).Prime ∧ (24 * (52 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_53 : ∃ a : ℕ, (a ≤ 53 ∧ (24 * a + 1).Prime ∧ (24 * (53 - a) + 5).Prime) ∨ (a < 53 ∧ (24 * a + 17).Prime ∧ (24 * (53 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_54 : ∃ a : ℕ, (a ≤ 54 ∧ (24 * a + 1).Prime ∧ (24 * (54 - a) + 5).Prime) ∨ (a < 54 ∧ (24 * a + 17).Prime ∧ (24 * (54 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_55 : ∃ a : ℕ, (a ≤ 55 ∧ (24 * a + 1).Prime ∧ (24 * (55 - a) + 5).Prime) ∨ (a < 55 ∧ (24 * a + 17).Prime ∧ (24 * (55 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_56 : ∃ a : ℕ, (a ≤ 56 ∧ (24 * a + 1).Prime ∧ (24 * (56 - a) + 5).Prime) ∨ (a < 56 ∧ (24 * a + 17).Prime ∧ (24 * (56 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_57 : ∃ a : ℕ, (a ≤ 57 ∧ (24 * a + 1).Prime ∧ (24 * (57 - a) + 5).Prime) ∨ (a < 57 ∧ (24 * a + 17).Prime ∧ (24 * (57 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_58 : ∃ a : ℕ, (a ≤ 58 ∧ (24 * a + 1).Prime ∧ (24 * (58 - a) + 5).Prime) ∨ (a < 58 ∧ (24 * a + 17).Prime ∧ (24 * (58 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_59 : ∃ a : ℕ, (a ≤ 59 ∧ (24 * a + 1).Prime ∧ (24 * (59 - a) + 5).Prime) ∨ (a < 59 ∧ (24 * a + 17).Prime ∧ (24 * (59 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_60 : ∃ a : ℕ, (a ≤ 60 ∧ (24 * a + 1).Prime ∧ (24 * (60 - a) + 5).Prime) ∨ (a < 60 ∧ (24 * a + 17).Prime ∧ (24 * (60 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_61 : ∃ a : ℕ, (a ≤ 61 ∧ (24 * a + 1).Prime ∧ (24 * (61 - a) + 5).Prime) ∨ (a < 61 ∧ (24 * a + 17).Prime ∧ (24 * (61 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_62 : ∃ a : ℕ, (a ≤ 62 ∧ (24 * a + 1).Prime ∧ (24 * (62 - a) + 5).Prime) ∨ (a < 62 ∧ (24 * a + 17).Prime ∧ (24 * (62 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_63 : ∃ a : ℕ, (a ≤ 63 ∧ (24 * a + 1).Prime ∧ (24 * (63 - a) + 5).Prime) ∨ (a < 63 ∧ (24 * a + 17).Prime ∧ (24 * (63 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_64 : ∃ a : ℕ, (a ≤ 64 ∧ (24 * a + 1).Prime ∧ (24 * (64 - a) + 5).Prime) ∨ (a < 64 ∧ (24 * a + 17).Prime ∧ (24 * (64 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_65 : ∃ a : ℕ, (a ≤ 65 ∧ (24 * a + 1).Prime ∧ (24 * (65 - a) + 5).Prime) ∨ (a < 65 ∧ (24 * a + 17).Prime ∧ (24 * (65 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_66 : ∃ a : ℕ, (a ≤ 66 ∧ (24 * a + 1).Prime ∧ (24 * (66 - a) + 5).Prime) ∨ (a < 66 ∧ (24 * a + 17).Prime ∧ (24 * (66 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_67 : ∃ a : ℕ, (a ≤ 67 ∧ (24 * a + 1).Prime ∧ (24 * (67 - a) + 5).Prime) ∨ (a < 67 ∧ (24 * a + 17).Prime ∧ (24 * (67 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_68 : ∃ a : ℕ, (a ≤ 68 ∧ (24 * a + 1).Prime ∧ (24 * (68 - a) + 5).Prime) ∨ (a < 68 ∧ (24 * a + 17).Prime ∧ (24 * (68 - a - 1) + 13).Prime) :=
  ⟨14, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_69 : ∃ a : ℕ, (a ≤ 69 ∧ (24 * a + 1).Prime ∧ (24 * (69 - a) + 5).Prime) ∨ (a < 69 ∧ (24 * a + 17).Prime ∧ (24 * (69 - a - 1) + 13).Prime) :=
  ⟨18, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_70 : ∃ a : ℕ, (a ≤ 70 ∧ (24 * a + 1).Prime ∧ (24 * (70 - a) + 5).Prime) ∨ (a < 70 ∧ (24 * a + 17).Prime ∧ (24 * (70 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_71 : ∃ a : ℕ, (a ≤ 71 ∧ (24 * a + 1).Prime ∧ (24 * (71 - a) + 5).Prime) ∨ (a < 71 ∧ (24 * a + 17).Prime ∧ (24 * (71 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_72 : ∃ a : ℕ, (a ≤ 72 ∧ (24 * a + 1).Prime ∧ (24 * (72 - a) + 5).Prime) ∨ (a < 72 ∧ (24 * a + 17).Prime ∧ (24 * (72 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_73 : ∃ a : ℕ, (a ≤ 73 ∧ (24 * a + 1).Prime ∧ (24 * (73 - a) + 5).Prime) ∨ (a < 73 ∧ (24 * a + 17).Prime ∧ (24 * (73 - a - 1) + 13).Prime) :=
  ⟨19, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_74 : ∃ a : ℕ, (a ≤ 74 ∧ (24 * a + 1).Prime ∧ (24 * (74 - a) + 5).Prime) ∨ (a < 74 ∧ (24 * a + 17).Prime ∧ (24 * (74 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_75 : ∃ a : ℕ, (a ≤ 75 ∧ (24 * a + 1).Prime ∧ (24 * (75 - a) + 5).Prime) ∨ (a < 75 ∧ (24 * a + 17).Prime ∧ (24 * (75 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_76 : ∃ a : ℕ, (a ≤ 76 ∧ (24 * a + 1).Prime ∧ (24 * (76 - a) + 5).Prime) ∨ (a < 76 ∧ (24 * a + 17).Prime ∧ (24 * (76 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_77 : ∃ a : ℕ, (a ≤ 77 ∧ (24 * a + 1).Prime ∧ (24 * (77 - a) + 5).Prime) ∨ (a < 77 ∧ (24 * a + 17).Prime ∧ (24 * (77 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_78 : ∃ a : ℕ, (a ≤ 78 ∧ (24 * a + 1).Prime ∧ (24 * (78 - a) + 5).Prime) ∨ (a < 78 ∧ (24 * a + 17).Prime ∧ (24 * (78 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_79 : ∃ a : ℕ, (a ≤ 79 ∧ (24 * a + 1).Prime ∧ (24 * (79 - a) + 5).Prime) ∨ (a < 79 ∧ (24 * a + 17).Prime ∧ (24 * (79 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_80 : ∃ a : ℕ, (a ≤ 80 ∧ (24 * a + 1).Prime ∧ (24 * (80 - a) + 5).Prime) ∨ (a < 80 ∧ (24 * a + 17).Prime ∧ (24 * (80 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_81 : ∃ a : ℕ, (a ≤ 81 ∧ (24 * a + 1).Prime ∧ (24 * (81 - a) + 5).Prime) ∨ (a < 81 ∧ (24 * a + 17).Prime ∧ (24 * (81 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_82 : ∃ a : ℕ, (a ≤ 82 ∧ (24 * a + 1).Prime ∧ (24 * (82 - a) + 5).Prime) ∨ (a < 82 ∧ (24 * a + 17).Prime ∧ (24 * (82 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_83 : ∃ a : ℕ, (a ≤ 83 ∧ (24 * a + 1).Prime ∧ (24 * (83 - a) + 5).Prime) ∨ (a < 83 ∧ (24 * a + 17).Prime ∧ (24 * (83 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_84 : ∃ a : ℕ, (a ≤ 84 ∧ (24 * a + 1).Prime ∧ (24 * (84 - a) + 5).Prime) ∨ (a < 84 ∧ (24 * a + 17).Prime ∧ (24 * (84 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_85 : ∃ a : ℕ, (a ≤ 85 ∧ (24 * a + 1).Prime ∧ (24 * (85 - a) + 5).Prime) ∨ (a < 85 ∧ (24 * a + 17).Prime ∧ (24 * (85 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_86 : ∃ a : ℕ, (a ≤ 86 ∧ (24 * a + 1).Prime ∧ (24 * (86 - a) + 5).Prime) ∨ (a < 86 ∧ (24 * a + 17).Prime ∧ (24 * (86 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_87 : ∃ a : ℕ, (a ≤ 87 ∧ (24 * a + 1).Prime ∧ (24 * (87 - a) + 5).Prime) ∨ (a < 87 ∧ (24 * a + 17).Prime ∧ (24 * (87 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_88 : ∃ a : ℕ, (a ≤ 88 ∧ (24 * a + 1).Prime ∧ (24 * (88 - a) + 5).Prime) ∨ (a < 88 ∧ (24 * a + 17).Prime ∧ (24 * (88 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_89 : ∃ a : ℕ, (a ≤ 89 ∧ (24 * a + 1).Prime ∧ (24 * (89 - a) + 5).Prime) ∨ (a < 89 ∧ (24 * a + 17).Prime ∧ (24 * (89 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_90 : ∃ a : ℕ, (a ≤ 90 ∧ (24 * a + 1).Prime ∧ (24 * (90 - a) + 5).Prime) ∨ (a < 90 ∧ (24 * a + 17).Prime ∧ (24 * (90 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_91 : ∃ a : ℕ, (a ≤ 91 ∧ (24 * a + 1).Prime ∧ (24 * (91 - a) + 5).Prime) ∨ (a < 91 ∧ (24 * a + 17).Prime ∧ (24 * (91 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_92 : ∃ a : ℕ, (a ≤ 92 ∧ (24 * a + 1).Prime ∧ (24 * (92 - a) + 5).Prime) ∨ (a < 92 ∧ (24 * a + 17).Prime ∧ (24 * (92 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_93 : ∃ a : ℕ, (a ≤ 93 ∧ (24 * a + 1).Prime ∧ (24 * (93 - a) + 5).Prime) ∨ (a < 93 ∧ (24 * a + 17).Prime ∧ (24 * (93 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_94 : ∃ a : ℕ, (a ≤ 94 ∧ (24 * a + 1).Prime ∧ (24 * (94 - a) + 5).Prime) ∨ (a < 94 ∧ (24 * a + 17).Prime ∧ (24 * (94 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_95 : ∃ a : ℕ, (a ≤ 95 ∧ (24 * a + 1).Prime ∧ (24 * (95 - a) + 5).Prime) ∨ (a < 95 ∧ (24 * a + 17).Prime ∧ (24 * (95 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_96 : ∃ a : ℕ, (a ≤ 96 ∧ (24 * a + 1).Prime ∧ (24 * (96 - a) + 5).Prime) ∨ (a < 96 ∧ (24 * a + 17).Prime ∧ (24 * (96 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_97 : ∃ a : ℕ, (a ≤ 97 ∧ (24 * a + 1).Prime ∧ (24 * (97 - a) + 5).Prime) ∨ (a < 97 ∧ (24 * a + 17).Prime ∧ (24 * (97 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_98 : ∃ a : ℕ, (a ≤ 98 ∧ (24 * a + 1).Prime ∧ (24 * (98 - a) + 5).Prime) ∨ (a < 98 ∧ (24 * a + 17).Prime ∧ (24 * (98 - a - 1) + 13).Prime) :=
  ⟨17, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_99 : ∃ a : ℕ, (a ≤ 99 ∧ (24 * a + 1).Prime ∧ (24 * (99 - a) + 5).Prime) ∨ (a < 99 ∧ (24 * a + 17).Prime ∧ (24 * (99 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_100 : ∃ a : ℕ, (a ≤ 100 ∧ (24 * a + 1).Prime ∧ (24 * (100 - a) + 5).Prime) ∨ (a < 100 ∧ (24 * a + 17).Prime ∧ (24 * (100 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_101 : ∃ a : ℕ, (a ≤ 101 ∧ (24 * a + 1).Prime ∧ (24 * (101 - a) + 5).Prime) ∨ (a < 101 ∧ (24 * a + 17).Prime ∧ (24 * (101 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_102 : ∃ a : ℕ, (a ≤ 102 ∧ (24 * a + 1).Prime ∧ (24 * (102 - a) + 5).Prime) ∨ (a < 102 ∧ (24 * a + 17).Prime ∧ (24 * (102 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_103 : ∃ a : ℕ, (a ≤ 103 ∧ (24 * a + 1).Prime ∧ (24 * (103 - a) + 5).Prime) ∨ (a < 103 ∧ (24 * a + 17).Prime ∧ (24 * (103 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_104 : ∃ a : ℕ, (a ≤ 104 ∧ (24 * a + 1).Prime ∧ (24 * (104 - a) + 5).Prime) ∨ (a < 104 ∧ (24 * a + 17).Prime ∧ (24 * (104 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_105 : ∃ a : ℕ, (a ≤ 105 ∧ (24 * a + 1).Prime ∧ (24 * (105 - a) + 5).Prime) ∨ (a < 105 ∧ (24 * a + 17).Prime ∧ (24 * (105 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_106 : ∃ a : ℕ, (a ≤ 106 ∧ (24 * a + 1).Prime ∧ (24 * (106 - a) + 5).Prime) ∨ (a < 106 ∧ (24 * a + 17).Prime ∧ (24 * (106 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_107 : ∃ a : ℕ, (a ≤ 107 ∧ (24 * a + 1).Prime ∧ (24 * (107 - a) + 5).Prime) ∨ (a < 107 ∧ (24 * a + 17).Prime ∧ (24 * (107 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_108 : ∃ a : ℕ, (a ≤ 108 ∧ (24 * a + 1).Prime ∧ (24 * (108 - a) + 5).Prime) ∨ (a < 108 ∧ (24 * a + 17).Prime ∧ (24 * (108 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_109 : ∃ a : ℕ, (a ≤ 109 ∧ (24 * a + 1).Prime ∧ (24 * (109 - a) + 5).Prime) ∨ (a < 109 ∧ (24 * a + 17).Prime ∧ (24 * (109 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_110 : ∃ a : ℕ, (a ≤ 110 ∧ (24 * a + 1).Prime ∧ (24 * (110 - a) + 5).Prime) ∨ (a < 110 ∧ (24 * a + 17).Prime ∧ (24 * (110 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_111 : ∃ a : ℕ, (a ≤ 111 ∧ (24 * a + 1).Prime ∧ (24 * (111 - a) + 5).Prime) ∨ (a < 111 ∧ (24 * a + 17).Prime ∧ (24 * (111 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_112 : ∃ a : ℕ, (a ≤ 112 ∧ (24 * a + 1).Prime ∧ (24 * (112 - a) + 5).Prime) ∨ (a < 112 ∧ (24 * a + 17).Prime ∧ (24 * (112 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_113 : ∃ a : ℕ, (a ≤ 113 ∧ (24 * a + 1).Prime ∧ (24 * (113 - a) + 5).Prime) ∨ (a < 113 ∧ (24 * a + 17).Prime ∧ (24 * (113 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_114 : ∃ a : ℕ, (a ≤ 114 ∧ (24 * a + 1).Prime ∧ (24 * (114 - a) + 5).Prime) ∨ (a < 114 ∧ (24 * a + 17).Prime ∧ (24 * (114 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_115 : ∃ a : ℕ, (a ≤ 115 ∧ (24 * a + 1).Prime ∧ (24 * (115 - a) + 5).Prime) ∨ (a < 115 ∧ (24 * a + 17).Prime ∧ (24 * (115 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_116 : ∃ a : ℕ, (a ≤ 116 ∧ (24 * a + 1).Prime ∧ (24 * (116 - a) + 5).Prime) ∨ (a < 116 ∧ (24 * a + 17).Prime ∧ (24 * (116 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_117 : ∃ a : ℕ, (a ≤ 117 ∧ (24 * a + 1).Prime ∧ (24 * (117 - a) + 5).Prime) ∨ (a < 117 ∧ (24 * a + 17).Prime ∧ (24 * (117 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_118 : ∃ a : ℕ, (a ≤ 118 ∧ (24 * a + 1).Prime ∧ (24 * (118 - a) + 5).Prime) ∨ (a < 118 ∧ (24 * a + 17).Prime ∧ (24 * (118 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_119 : ∃ a : ℕ, (a ≤ 119 ∧ (24 * a + 1).Prime ∧ (24 * (119 - a) + 5).Prime) ∨ (a < 119 ∧ (24 * a + 17).Prime ∧ (24 * (119 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_120 : ∃ a : ℕ, (a ≤ 120 ∧ (24 * a + 1).Prime ∧ (24 * (120 - a) + 5).Prime) ∨ (a < 120 ∧ (24 * a + 17).Prime ∧ (24 * (120 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_121 : ∃ a : ℕ, (a ≤ 121 ∧ (24 * a + 1).Prime ∧ (24 * (121 - a) + 5).Prime) ∨ (a < 121 ∧ (24 * a + 17).Prime ∧ (24 * (121 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_122 : ∃ a : ℕ, (a ≤ 122 ∧ (24 * a + 1).Prime ∧ (24 * (122 - a) + 5).Prime) ∨ (a < 122 ∧ (24 * a + 17).Prime ∧ (24 * (122 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_123 : ∃ a : ℕ, (a ≤ 123 ∧ (24 * a + 1).Prime ∧ (24 * (123 - a) + 5).Prime) ∨ (a < 123 ∧ (24 * a + 17).Prime ∧ (24 * (123 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_124 : ∃ a : ℕ, (a ≤ 124 ∧ (24 * a + 1).Prime ∧ (24 * (124 - a) + 5).Prime) ∨ (a < 124 ∧ (24 * a + 17).Prime ∧ (24 * (124 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_125 : ∃ a : ℕ, (a ≤ 125 ∧ (24 * a + 1).Prime ∧ (24 * (125 - a) + 5).Prime) ∨ (a < 125 ∧ (24 * a + 17).Prime ∧ (24 * (125 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_126 : ∃ a : ℕ, (a ≤ 126 ∧ (24 * a + 1).Prime ∧ (24 * (126 - a) + 5).Prime) ∨ (a < 126 ∧ (24 * a + 17).Prime ∧ (24 * (126 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_127 : ∃ a : ℕ, (a ≤ 127 ∧ (24 * a + 1).Prime ∧ (24 * (127 - a) + 5).Prime) ∨ (a < 127 ∧ (24 * a + 17).Prime ∧ (24 * (127 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_128 : ∃ a : ℕ, (a ≤ 128 ∧ (24 * a + 1).Prime ∧ (24 * (128 - a) + 5).Prime) ∨ (a < 128 ∧ (24 * a + 17).Prime ∧ (24 * (128 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_129 : ∃ a : ℕ, (a ≤ 129 ∧ (24 * a + 1).Prime ∧ (24 * (129 - a) + 5).Prime) ∨ (a < 129 ∧ (24 * a + 17).Prime ∧ (24 * (129 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_130 : ∃ a : ℕ, (a ≤ 130 ∧ (24 * a + 1).Prime ∧ (24 * (130 - a) + 5).Prime) ∨ (a < 130 ∧ (24 * a + 17).Prime ∧ (24 * (130 - a - 1) + 13).Prime) :=
  ⟨14, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_131 : ∃ a : ℕ, (a ≤ 131 ∧ (24 * a + 1).Prime ∧ (24 * (131 - a) + 5).Prime) ∨ (a < 131 ∧ (24 * a + 17).Prime ∧ (24 * (131 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_132 : ∃ a : ℕ, (a ≤ 132 ∧ (24 * a + 1).Prime ∧ (24 * (132 - a) + 5).Prime) ∨ (a < 132 ∧ (24 * a + 17).Prime ∧ (24 * (132 - a - 1) + 13).Prime) :=
  ⟨13, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_133 : ∃ a : ℕ, (a ≤ 133 ∧ (24 * a + 1).Prime ∧ (24 * (133 - a) + 5).Prime) ∨ (a < 133 ∧ (24 * a + 17).Prime ∧ (24 * (133 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_134 : ∃ a : ℕ, (a ≤ 134 ∧ (24 * a + 1).Prime ∧ (24 * (134 - a) + 5).Prime) ∨ (a < 134 ∧ (24 * a + 17).Prime ∧ (24 * (134 - a - 1) + 13).Prime) :=
  ⟨13, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_135 : ∃ a : ℕ, (a ≤ 135 ∧ (24 * a + 1).Prime ∧ (24 * (135 - a) + 5).Prime) ∨ (a < 135 ∧ (24 * a + 17).Prime ∧ (24 * (135 - a - 1) + 13).Prime) :=
  ⟨14, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_136 : ∃ a : ℕ, (a ≤ 136 ∧ (24 * a + 1).Prime ∧ (24 * (136 - a) + 5).Prime) ∨ (a < 136 ∧ (24 * a + 17).Prime ∧ (24 * (136 - a - 1) + 13).Prime) :=
  ⟨13, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_137 : ∃ a : ℕ, (a ≤ 137 ∧ (24 * a + 1).Prime ∧ (24 * (137 - a) + 5).Prime) ∨ (a < 137 ∧ (24 * a + 17).Prime ∧ (24 * (137 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_138 : ∃ a : ℕ, (a ≤ 138 ∧ (24 * a + 1).Prime ∧ (24 * (138 - a) + 5).Prime) ∨ (a < 138 ∧ (24 * a + 17).Prime ∧ (24 * (138 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_139 : ∃ a : ℕ, (a ≤ 139 ∧ (24 * a + 1).Prime ∧ (24 * (139 - a) + 5).Prime) ∨ (a < 139 ∧ (24 * a + 17).Prime ∧ (24 * (139 - a - 1) + 13).Prime) :=
  ⟨18, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_140 : ∃ a : ℕ, (a ≤ 140 ∧ (24 * a + 1).Prime ∧ (24 * (140 - a) + 5).Prime) ∨ (a < 140 ∧ (24 * a + 17).Prime ∧ (24 * (140 - a - 1) + 13).Prime) :=
  ⟨17, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_141 : ∃ a : ℕ, (a ≤ 141 ∧ (24 * a + 1).Prime ∧ (24 * (141 - a) + 5).Prime) ∨ (a < 141 ∧ (24 * a + 17).Prime ∧ (24 * (141 - a - 1) + 13).Prime) :=
  ⟨18, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_142 : ∃ a : ℕ, (a ≤ 142 ∧ (24 * a + 1).Prime ∧ (24 * (142 - a) + 5).Prime) ∨ (a < 142 ∧ (24 * a + 17).Prime ∧ (24 * (142 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_143 : ∃ a : ℕ, (a ≤ 143 ∧ (24 * a + 1).Prime ∧ (24 * (143 - a) + 5).Prime) ∨ (a < 143 ∧ (24 * a + 17).Prime ∧ (24 * (143 - a - 1) + 13).Prime) :=
  ⟨24, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_144 : ∃ a : ℕ, (a ≤ 144 ∧ (24 * a + 1).Prime ∧ (24 * (144 - a) + 5).Prime) ∨ (a < 144 ∧ (24 * a + 17).Prime ∧ (24 * (144 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_145 : ∃ a : ℕ, (a ≤ 145 ∧ (24 * a + 1).Prime ∧ (24 * (145 - a) + 5).Prime) ∨ (a < 145 ∧ (24 * a + 17).Prime ∧ (24 * (145 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_146 : ∃ a : ℕ, (a ≤ 146 ∧ (24 * a + 1).Prime ∧ (24 * (146 - a) + 5).Prime) ∨ (a < 146 ∧ (24 * a + 17).Prime ∧ (24 * (146 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_147 : ∃ a : ℕ, (a ≤ 147 ∧ (24 * a + 1).Prime ∧ (24 * (147 - a) + 5).Prime) ∨ (a < 147 ∧ (24 * a + 17).Prime ∧ (24 * (147 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_148 : ∃ a : ℕ, (a ≤ 148 ∧ (24 * a + 1).Prime ∧ (24 * (148 - a) + 5).Prime) ∨ (a < 148 ∧ (24 * a + 17).Prime ∧ (24 * (148 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_149 : ∃ a : ℕ, (a ≤ 149 ∧ (24 * a + 1).Prime ∧ (24 * (149 - a) + 5).Prime) ∨ (a < 149 ∧ (24 * a + 17).Prime ∧ (24 * (149 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_150 : ∃ a : ℕ, (a ≤ 150 ∧ (24 * a + 1).Prime ∧ (24 * (150 - a) + 5).Prime) ∨ (a < 150 ∧ (24 * a + 17).Prime ∧ (24 * (150 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_151 : ∃ a : ℕ, (a ≤ 151 ∧ (24 * a + 1).Prime ∧ (24 * (151 - a) + 5).Prime) ∨ (a < 151 ∧ (24 * a + 17).Prime ∧ (24 * (151 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_152 : ∃ a : ℕ, (a ≤ 152 ∧ (24 * a + 1).Prime ∧ (24 * (152 - a) + 5).Prime) ∨ (a < 152 ∧ (24 * a + 17).Prime ∧ (24 * (152 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_153 : ∃ a : ℕ, (a ≤ 153 ∧ (24 * a + 1).Prime ∧ (24 * (153 - a) + 5).Prime) ∨ (a < 153 ∧ (24 * a + 17).Prime ∧ (24 * (153 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_154 : ∃ a : ℕ, (a ≤ 154 ∧ (24 * a + 1).Prime ∧ (24 * (154 - a) + 5).Prime) ∨ (a < 154 ∧ (24 * a + 17).Prime ∧ (24 * (154 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_155 : ∃ a : ℕ, (a ≤ 155 ∧ (24 * a + 1).Prime ∧ (24 * (155 - a) + 5).Prime) ∨ (a < 155 ∧ (24 * a + 17).Prime ∧ (24 * (155 - a - 1) + 13).Prime) :=
  ⟨8, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_156 : ∃ a : ℕ, (a ≤ 156 ∧ (24 * a + 1).Prime ∧ (24 * (156 - a) + 5).Prime) ∨ (a < 156 ∧ (24 * a + 17).Prime ∧ (24 * (156 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_157 : ∃ a : ℕ, (a ≤ 157 ∧ (24 * a + 1).Prime ∧ (24 * (157 - a) + 5).Prime) ∨ (a < 157 ∧ (24 * a + 17).Prime ∧ (24 * (157 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_158 : ∃ a : ℕ, (a ≤ 158 ∧ (24 * a + 1).Prime ∧ (24 * (158 - a) + 5).Prime) ∨ (a < 158 ∧ (24 * a + 17).Prime ∧ (24 * (158 - a - 1) + 13).Prime) :=
  ⟨4, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_159 : ∃ a : ℕ, (a ≤ 159 ∧ (24 * a + 1).Prime ∧ (24 * (159 - a) + 5).Prime) ∨ (a < 159 ∧ (24 * a + 17).Prime ∧ (24 * (159 - a - 1) + 13).Prime) :=
  ⟨10, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_160 : ∃ a : ℕ, (a ≤ 160 ∧ (24 * a + 1).Prime ∧ (24 * (160 - a) + 5).Prime) ∨ (a < 160 ∧ (24 * a + 17).Prime ∧ (24 * (160 - a - 1) + 13).Prime) :=
  ⟨13, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_161 : ∃ a : ℕ, (a ≤ 161 ∧ (24 * a + 1).Prime ∧ (24 * (161 - a) + 5).Prime) ∨ (a < 161 ∧ (24 * a + 17).Prime ∧ (24 * (161 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_162 : ∃ a : ℕ, (a ≤ 162 ∧ (24 * a + 1).Prime ∧ (24 * (162 - a) + 5).Prime) ∨ (a < 162 ∧ (24 * a + 17).Prime ∧ (24 * (162 - a - 1) + 13).Prime) :=
  ⟨3, Or.inl ⟨by norm_num, by norm_num, by norm_num⟩⟩
private theorem exists_block_13_32 (k : ℕ) (hlo : 13 ≤ k) (hhi : k ≤ 32) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact exists_13
  · exact exists_14
  · exact exists_15
  · exact exists_16
  · exact exists_17
  · exact exists_18
  · exact exists_19
  · exact exists_20
  · exact exists_21
  · exact exists_22
  · exact exists_23
  · exact exists_24
  · exact exists_25
  · exact exists_26
  · exact exists_27
  · exact exists_28
  · exact exists_29
  · exact exists_30
  · exact exists_31
  · exact exists_32
private theorem exists_block_33_52 (k : ℕ) (hlo : 33 ≤ k) (hhi : k ≤ 52) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact exists_33
  · exact exists_34
  · exact exists_35
  · exact exists_36
  · exact exists_37
  · exact exists_38
  · exact exists_39
  · exact exists_40
  · exact exists_41
  · exact exists_42
  · exact exists_43
  · exact exists_44
  · exact exists_45
  · exact exists_46
  · exact exists_47
  · exact exists_48
  · exact exists_49
  · exact exists_50
  · exact exists_51
  · exact exists_52
private theorem exists_block_53_72 (k : ℕ) (hlo : 53 ≤ k) (hhi : k ≤ 72) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact exists_53
  · exact exists_54
  · exact exists_55
  · exact exists_56
  · exact exists_57
  · exact exists_58
  · exact exists_59
  · exact exists_60
  · exact exists_61
  · exact exists_62
  · exact exists_63
  · exact exists_64
  · exact exists_65
  · exact exists_66
  · exact exists_67
  · exact exists_68
  · exact exists_69
  · exact exists_70
  · exact exists_71
  · exact exists_72
private theorem exists_block_73_92 (k : ℕ) (hlo : 73 ≤ k) (hhi : k ≤ 92) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact exists_73
  · exact exists_74
  · exact exists_75
  · exact exists_76
  · exact exists_77
  · exact exists_78
  · exact exists_79
  · exact exists_80
  · exact exists_81
  · exact exists_82
  · exact exists_83
  · exact exists_84
  · exact exists_85
  · exact exists_86
  · exact exists_87
  · exact exists_88
  · exact exists_89
  · exact exists_90
  · exact exists_91
  · exact exists_92
private theorem exists_block_93_112 (k : ℕ) (hlo : 93 ≤ k) (hhi : k ≤ 112) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact exists_93
  · exact exists_94
  · exact exists_95
  · exact exists_96
  · exact exists_97
  · exact exists_98
  · exact exists_99
  · exact exists_100
  · exact exists_101
  · exact exists_102
  · exact exists_103
  · exact exists_104
  · exact exists_105
  · exact exists_106
  · exact exists_107
  · exact exists_108
  · exact exists_109
  · exact exists_110
  · exact exists_111
  · exact exists_112
private theorem exists_block_113_132 (k : ℕ) (hlo : 113 ≤ k) (hhi : k ≤ 132) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact exists_113
  · exact exists_114
  · exact exists_115
  · exact exists_116
  · exact exists_117
  · exact exists_118
  · exact exists_119
  · exact exists_120
  · exact exists_121
  · exact exists_122
  · exact exists_123
  · exact exists_124
  · exact exists_125
  · exact exists_126
  · exact exists_127
  · exact exists_128
  · exact exists_129
  · exact exists_130
  · exact exists_131
  · exact exists_132
private theorem exists_block_133_152 (k : ℕ) (hlo : 133 ≤ k) (hhi : k ≤ 152) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact exists_133
  · exact exists_134
  · exact exists_135
  · exact exists_136
  · exact exists_137
  · exact exists_138
  · exact exists_139
  · exact exists_140
  · exact exists_141
  · exact exists_142
  · exact exists_143
  · exact exists_144
  · exact exists_145
  · exact exists_146
  · exact exists_147
  · exact exists_148
  · exact exists_149
  · exact exists_150
  · exact exists_151
  · exact exists_152
private theorem exists_block_153_162 (k : ℕ) (hlo : 153 ≤ k) (hhi : k ≤ 162) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  interval_cases k
  · exact exists_153
  · exact exists_154
  · exact exists_155
  · exact exists_156
  · exact exists_157
  · exact exists_158
  · exact exists_159
  · exact exists_160
  · exact exists_161
  · exact exists_162

private theorem exists_of_range (k : ℕ) (hn : 12 < k) (hN : k ≤ 162) :
    ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime) := by
  rcases Nat.lt_or_ge k 33 with h33 | h33
  · exact exists_block_13_32 k (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h33)
  rcases Nat.lt_or_ge k 53 with h53 | h53
  · exact exists_block_33_52 k h33 (Nat.lt_succ_iff.mp h53)
  rcases Nat.lt_or_ge k 73 with h73 | h73
  · exact exists_block_53_72 k h53 (Nat.lt_succ_iff.mp h73)
  rcases Nat.lt_or_ge k 93 with h93 | h93
  · exact exists_block_73_92 k h73 (Nat.lt_succ_iff.mp h93)
  rcases Nat.lt_or_ge k 113 with h113 | h113
  · exact exists_block_93_112 k h93 (Nat.lt_succ_iff.mp h113)
  rcases Nat.lt_or_ge k 133 with h133 | h133
  · exact exists_block_113_132 k h113 (Nat.lt_succ_iff.mp h133)
  rcases Nat.lt_or_ge k 153 with h153 | h153
  · exact exists_block_133_152 k h133 (Nat.lt_succ_iff.mp h153)
  exact exists_block_153_162 k h153 hN

def H1 : Prop :=
  ∀ k : ℕ, 13 ≤ k → k ≤ 162 → ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

def H2 : Prop :=
  ∀ k : ℕ, 162 < k → ∃ a : ℕ, (a ≤ k ∧ (24 * a + 1).Prime ∧ (24 * (k - a) + 5).Prime) ∨ (a < k ∧ (24 * a + 17).Prime ∧ (24 * (k - a - 1) + 13).Prime)

theorem H1_holds : H1 := by
  intro k hn hN
  exact exists_of_range k hn hN

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1.H1 := by
  intro h1 h2 k hk
  rcases Nat.lt_or_ge 162 k with h | h
  · exact h2 k h
  · exact h1 k hk h

end OMA.R_oeis_a071636_R1_H2_R1_H1_R1
