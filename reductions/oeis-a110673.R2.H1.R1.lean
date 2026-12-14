import OMAReductions.R_oeis_a110673_R2
import Mathlib

/-
For every m with 0 < m <= 40, 4*m is a difference of two primes.
The implication in that hypothesis is therefore immediate on this range.
The leftover is every m > 40.
-/

namespace OMA.R_oeis_a110673_R2_H1_R1

private theorem at_1
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 1 := by
  exfalso
  apply h
  exact ⟨7, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_2
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 2 := by
  exfalso
  apply h
  exact ⟨11, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_3
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 3 := by
  exfalso
  apply h
  exact ⟨17, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_4
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 4) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 4 := by
  exfalso
  apply h
  exact ⟨19, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_5
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 5) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 5 := by
  exfalso
  apply h
  exact ⟨23, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_6
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 6) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 6 := by
  exfalso
  apply h
  exact ⟨29, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_7
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 7) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 7 := by
  exfalso
  apply h
  exact ⟨31, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_8
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 8) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 8 := by
  exfalso
  apply h
  exact ⟨37, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_9
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 9) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 9 := by
  exfalso
  apply h
  exact ⟨41, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_10
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 10) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 10 := by
  exfalso
  apply h
  exact ⟨43, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_11
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 11) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 11 := by
  exfalso
  apply h
  exact ⟨47, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_12
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 12) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 12 := by
  exfalso
  apply h
  exact ⟨53, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_13
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 13) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 13 := by
  exfalso
  apply h
  exact ⟨59, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_14
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 14) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 14 := by
  exfalso
  apply h
  exact ⟨59, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_15
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 15) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 15 := by
  exfalso
  apply h
  exact ⟨67, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_16
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 16) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 16 := by
  exfalso
  apply h
  exact ⟨67, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_17
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 17) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 17 := by
  exfalso
  apply h
  exact ⟨71, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_18
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 18 := by
  exfalso
  apply h
  exact ⟨79, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_19
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 19) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 19 := by
  exfalso
  apply h
  exact ⟨79, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_20
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 20) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 20 := by
  exfalso
  apply h
  exact ⟨83, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_21
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 21) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 21 := by
  exfalso
  apply h
  exact ⟨89, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_22
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 22) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 22 := by
  exfalso
  apply h
  exact ⟨101, 13, by norm_num, by norm_num, by norm_num⟩

private theorem at_23
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 23) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 23 := by
  exfalso
  apply h
  exact ⟨97, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_24
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 24) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 24 := by
  exfalso
  apply h
  exact ⟨101, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_25
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 25) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 25 := by
  exfalso
  apply h
  exact ⟨103, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_26
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 26) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 26 := by
  exfalso
  apply h
  exact ⟨107, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_27
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 27) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 27 := by
  exfalso
  apply h
  exact ⟨113, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_28
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 28) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 28 := by
  exfalso
  apply h
  exact ⟨131, 19, by norm_num, by norm_num, by norm_num⟩

private theorem at_29
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 29) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 29 := by
  exfalso
  apply h
  exact ⟨127, 11, by norm_num, by norm_num, by norm_num⟩

private theorem at_30
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 30) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 30 := by
  exfalso
  apply h
  exact ⟨127, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_31
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 31) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 31 := by
  exfalso
  apply h
  exact ⟨127, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_32
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 32) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 32 := by
  exfalso
  apply h
  exact ⟨131, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_33
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 33) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 33 := by
  exfalso
  apply h
  exact ⟨137, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_34
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 34) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 34 := by
  exfalso
  apply h
  exact ⟨139, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_35
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 35) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 35 := by
  exfalso
  apply h
  exact ⟨151, 11, by norm_num, by norm_num, by norm_num⟩

private theorem at_36
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 36) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 36 := by
  exfalso
  apply h
  exact ⟨149, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_37
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 37) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 37 := by
  exfalso
  apply h
  exact ⟨151, 3, by norm_num, by norm_num, by norm_num⟩

private theorem at_38
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 38) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 38 := by
  exfalso
  apply h
  exact ⟨157, 5, by norm_num, by norm_num, by norm_num⟩

private theorem at_39
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 39) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 39 := by
  exfalso
  apply h
  exact ⟨163, 7, by norm_num, by norm_num, by norm_num⟩

private theorem at_40
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * 40) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * 40 := by
  exfalso
  apply h
  exact ⟨163, 3, by norm_num, by norm_num, by norm_num⟩

private theorem block_1_20 (m : ℕ) (hlo : 1 ≤ m) (hhi : m ≤ 20)
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m := by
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
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m := by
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
    (h : ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m := by
  have h1 : 1 ≤ m := Nat.succ_le_of_lt hpos
  rcases Nat.lt_or_ge m 21 with h21 | h21
  · exact block_1_20 m h1 (Nat.lt_succ_iff.mp h21) h
  exact block_21_40 m h21 hle h

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 40 →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * m) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m

def H2 : Prop :=
  ∀ m : ℕ, 40 < m →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p = q + 4 * m) →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 4 * m

theorem H1_holds : H1 := by
  intro m hpos hle h
  exact band m hpos hle h

theorem main : H1 → H2 → OMA.R_oeis_a110673_R2.H1 := by
  intro h1 h2 m hpos h
  by_cases hle : m ≤ 40
  · exact h1 m hpos hle h
  · exact h2 m (Nat.lt_of_not_ge hle) h

end OMA.R_oeis_a110673_R2_H1_R1
