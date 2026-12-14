import OMAReductions.R_oeis_a110673_R2
import Mathlib

/-
For every m with 0 < m <= 40, 4*m+2 is a difference of two primes.
The implication in the tail is therefore immediate on this range.
The leftover is every m > 40.
-/

namespace OMA.R_oeis_a110673_R2_H2_R1

private theorem at_1
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 1 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 1 + 2 := by
  exfalso
  apply h
  exact ⟨11, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_2
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 2 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 2 + 2 := by
  exfalso
  apply h
  exact ⟨13, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_3
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 3 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 3 + 2 := by
  exfalso
  apply h
  exact ⟨17, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_4
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 4 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 4 + 2 := by
  exfalso
  apply h
  exact ⟨23, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_5
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 5 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 5 + 2 := by
  exfalso
  apply h
  exact ⟨29, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_6
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 6 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 6 + 2 := by
  exfalso
  apply h
  exact ⟨29, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_7
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 7 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 7 + 2 := by
  exfalso
  apply h
  exact ⟨37, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_8
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 8 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 8 + 2 := by
  exfalso
  apply h
  exact ⟨37, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_9
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 9 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 9 + 2 := by
  exfalso
  apply h
  exact ⟨41, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_10
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 10 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 10 + 2 := by
  exfalso
  apply h
  exact ⟨47, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_11
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 11 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 11 + 2 := by
  exfalso
  apply h
  exact ⟨53, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_12
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 12 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 12 + 2 := by
  exfalso
  apply h
  exact ⟨53, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_13
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 13 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 13 + 2 := by
  exfalso
  apply h
  exact ⟨59, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_14
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 14 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 14 + 2 := by
  exfalso
  apply h
  exact ⟨61, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_15
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 15 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 15 + 2 := by
  exfalso
  apply h
  exact ⟨67, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_16
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 16 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 16 + 2 := by
  exfalso
  apply h
  exact ⟨71, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_17
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 17 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 17 + 2 := by
  exfalso
  apply h
  exact ⟨73, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_18
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 18 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 18 + 2 := by
  exfalso
  apply h
  exact ⟨79, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_19
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 19 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 19 + 2 := by
  exfalso
  apply h
  exact ⟨83, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_20
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 20 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 20 + 2 := by
  exfalso
  apply h
  exact ⟨89, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_21
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 21 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 21 + 2 := by
  exfalso
  apply h
  exact ⟨89, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_22
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 22 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 22 + 2 := by
  exfalso
  apply h
  exact ⟨97, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_23
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 23 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 23 + 2 := by
  exfalso
  apply h
  exact ⟨97, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_24
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 24 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 24 + 2 := by
  exfalso
  apply h
  exact ⟨101, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_25
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 25 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 25 + 2 := by
  exfalso
  apply h
  exact ⟨107, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_26
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 26 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 26 + 2 := by
  exfalso
  apply h
  exact ⟨109, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_27
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 27 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 27 + 2 := by
  exfalso
  apply h
  exact ⟨113, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_28
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 28 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 28 + 2 := by
  exfalso
  apply h
  exact ⟨127, 13, by norm_num, by norm_num, by norm_num⟩

private theorem at_29
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 29 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 29 + 2 := by
  exfalso
  apply h
  exact ⟨131, 13, by norm_num, by norm_num, by norm_num⟩

private theorem at_30
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 30 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 30 + 2 := by
  exfalso
  apply h
  exact ⟨127, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_31
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 31 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 31 + 2 := by
  exfalso
  apply h
  exact ⟨131, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_32
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 32 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 32 + 2 := by
  exfalso
  apply h
  exact ⟨137, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_33
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 33 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 33 + 2 := by
  exfalso
  apply h
  exact ⟨137, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_34
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 34 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 34 + 2 := by
  exfalso
  apply h
  exact ⟨149, 11, by norm_num, by norm_num, by norm_num⟩

private theorem at_35
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 35 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 35 + 2 := by
  exfalso
  apply h
  exact ⟨149, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_36
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 36 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 36 + 2 := by
  exfalso
  apply h
  exact ⟨149, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_37
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 37 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 37 + 2 := by
  exfalso
  apply h
  exact ⟨157, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_38
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 38 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 38 + 2 := by
  exfalso
  apply h
  exact ⟨157, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_39
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 39 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 39 + 2 := by
  exfalso
  apply h
  exact ⟨163, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_40
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * 40 + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 40 + 2 := by
  exfalso
  apply h
  exact ⟨167, 5, by norm_num, by norm_num, by norm_num⟩

private theorem block_1_20 (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 20)
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2 := by
  interval_cases m
  · exact at_1 h
  · exact at_2 h
  · exact at_3 h
  · exact at_4 h
  · exact at_5 h
  · exact at_6 h
  · exact at_7 h
  · exact at_8 h
  · exact at_9 h
  · exact at_10 h
  · exact at_11 h
  · exact at_12 h
  · exact at_13 h
  · exact at_14 h
  · exact at_15 h
  · exact at_16 h
  · exact at_17 h
  · exact at_18 h
  · exact at_19 h
  · exact at_20 h

private theorem block_21_40 (m : ℕ) (hlo : 21 ≤ m) (hhi : m ≤ 40)
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2 := by
  interval_cases m
  · exact at_21 h
  · exact at_22 h
  · exact at_23 h
  · exact at_24 h
  · exact at_25 h
  · exact at_26 h
  · exact at_27 h
  · exact at_28 h
  · exact at_29 h
  · exact at_30 h
  · exact at_31 h
  · exact at_32 h
  · exact at_33 h
  · exact at_34 h
  · exact at_35 h
  · exact at_36 h
  · exact at_37 h
  · exact at_38 h
  · exact at_39 h
  · exact at_40 h

private theorem band (m : ℕ) (hpos : 0 < m) (hle : m ≤ 40)
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2 := by
  have h1 : 1 ≤ m := Nat.succ_le_of_lt hpos
  rcases Nat.lt_or_ge m 21 with h21 | h21
  · exact block_1_20 m h1 (Nat.lt_succ_iff.mp h21) h
  exact block_21_40 m h21 hle h

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 40 →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

def H2 : Prop :=
  ∀ m : ℕ, 40 < m →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + (4 * m + 2)) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m + 2

theorem H1_holds : H1 := by
  intro m hpos hle h
  exact band m hpos hle h

theorem main : H1 → H2 → OMA.R_oeis_a110673_R2.H2 := by
  intro h1 h2 m hpos h
  by_cases hle : m ≤ 40
  · exact h1 m hpos hle h
  · exact h2 m (Nat.lt_of_not_ge hle) h

end OMA.R_oeis_a110673_R2_H2_R1
