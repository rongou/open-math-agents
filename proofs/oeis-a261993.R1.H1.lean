import OMAReductions.R_oeis_a261993_R1
import Mathlib

namespace OMA.A261993H1Proof

noncomputable def F (i : ℕ) : ℚ := (1 : ℚ) / ((OMA.S_oeis_a261993.prime i : ℚ) - 1)

theorem nthp {k n : ℕ} (hp : n.Prime) (hc : Nat.count Nat.Prime n = k) :
    Nat.nth Nat.Prime k = n := by
  rw [← hc]
  exact Nat.nth_count hp

theorem p1 : OMA.S_oeis_a261993.prime 1 = 2 := by
  show Nat.nth Nat.Prime 0 = 2
  exact nthp Nat.prime_two (by decide)

theorem p2 : OMA.S_oeis_a261993.prime 2 = 3 := by
  show Nat.nth Nat.Prime 1 = 3
  exact nthp Nat.prime_three (by decide)

theorem p3 : OMA.S_oeis_a261993.prime 3 = 5 := by
  show Nat.nth Nat.Prime 2 = 5
  exact nthp (by norm_num) (by decide)

theorem p4 : OMA.S_oeis_a261993.prime 4 = 7 := by
  show Nat.nth Nat.Prime 3 = 7
  exact nthp (by norm_num) (by decide)

theorem p5 : OMA.S_oeis_a261993.prime 5 = 11 := by
  show Nat.nth Nat.Prime 4 = 11
  exact nthp (by norm_num) (by decide)

theorem p6 : OMA.S_oeis_a261993.prime 6 = 13 := by
  show Nat.nth Nat.Prime 5 = 13
  exact nthp (by norm_num) (by decide)

theorem p18 : OMA.S_oeis_a261993.prime 18 = 61 := by
  show Nat.nth Nat.Prime 17 = 61
  exact nthp (by norm_num) (by decide)

theorem F1 : F 1 = 1 := by norm_num [F, p1]
theorem F2 : F 2 = 1 / 2 := by norm_num [F, p2]
theorem F3 : F 3 = 1 / 4 := by norm_num [F, p3]
theorem F4 : F 4 = 1 / 6 := by norm_num [F, p4]
theorem F5 : F 5 = 1 / 10 := by norm_num [F, p5]
theorem F6 : F 6 = 1 / 12 := by norm_num [F, p6]
theorem F18 : F 18 = 1 / 60 := by norm_num [F, p18]

theorem hIcc (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

theorem s26 : ∑ i ∈ Finset.Icc 2 6, F i = 1 / 10 + 1 := by
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, F2, F3, F4, F5, F6]

theorem s25 : ∑ i ∈ Finset.Icc 2 5, F i = 1 / 60 + 1 := by
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  norm_num [Finset.sum_range_succ, F2, F3, F4, F5]

theorem s55 : ∑ i ∈ Finset.Icc 5 5, F i = 1 / 10 := by
  rw [Finset.Icc_self, Finset.sum_singleton, F5]

theorem s1818 : ∑ i ∈ Finset.Icc 18 18, F i = 1 / 60 := by
  rw [Finset.Icc_self, Finset.sum_singleton, F18]

theorem s217 : ∑ i ∈ Finset.Icc 2 17, F i = ∑ i ∈ Finset.Icc 6 18, F i + 1 := by
  have i1 : Finset.Icc 2 17 = Finset.Ico 2 18 := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have i2 : Finset.Icc 6 18 = Finset.Ico 6 19 := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have e1 : ∑ i ∈ Finset.Ico 2 6, F i + ∑ i ∈ Finset.Ico 6 18, F i =
      ∑ i ∈ Finset.Ico 2 18, F i :=
    Finset.sum_Ico_consecutive F (by norm_num) (by norm_num)
  have e2 : ∑ i ∈ Finset.Ico 6 19, F i = ∑ i ∈ Finset.Ico 6 18, F i + F 18 :=
    Finset.sum_Ico_succ_top (by norm_num) F
  have e3 : ∑ i ∈ Finset.Ico 2 6, F i = 1 / 60 + 1 := by
    rw [Finset.sum_Ico_eq_sum_range]
    norm_num [Finset.sum_range_succ, F2, F3, F4, F5]
  rw [i1, i2, e2, ← e1, e3, F18]
  ring

theorem s1b (b : ℕ) (hb : 1 ≤ b) :
    ∑ i ∈ Finset.Icc 1 b, F i = ∑ i ∈ Finset.Icc 2 b, F i + 1 := by
  have e : ∑ i ∈ Finset.Ico 1 (b + 1), F i = F 1 + ∑ i ∈ Finset.Ico 2 (b + 1), F i :=
    Finset.sum_eq_sum_Ico_succ_bot (by omega) F
  rw [hIcc 1 b, hIcc 2 b, e, F1]
  exact add_comm _ _

end OMA.A261993H1Proof

open OMA.A261993H1Proof in
theorem OMA.solution : OMA.R_oeis_a261993_R1.H1 := by
  intro n hn p hp
  have mem : ∀ c d : ℕ, 1 ≤ c → c ≤ n → 1 ≤ d → d ≤ n →
      ((c, d) = (1, 1) ∨ (2 ≤ c ∧ c ≤ d ∧ (c, d) ≠ (5, 5) ∧ (c, d) ≠ (18, 18) ∧
        (c, d) ≠ (6, 18))) →
      (c, d) ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p : ℕ × ℕ =>
        p = (1, 1) ∨
          (2 ≤ p.1 ∧ p.1 ≤ p.2 ∧
            p ≠ (5, 5) ∧ p ≠ (18, 18) ∧ p ≠ (6, 18))) := by
    intro c d h1 h2 h3 h4 h5
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, Finset.mem_Icc.mpr ⟨h3, h4⟩⟩, h5⟩
  obtain ⟨a, b⟩ := p
  have hp' := Finset.mem_filter.mp hp
  have hprod := Finset.mem_product.mp hp'.1
  have ha := Finset.mem_Icc.mp hprod.1
  have hb := Finset.mem_Icc.mp hprod.2
  have hab : a ≤ b := hp'.2
  change 1 ≤ a ∧ a ≤ n at ha
  change 1 ≤ b ∧ b ≤ n at hb
  show ∃ q : ℕ × ℕ, q ∈ _ ∧
    Int.fract (∑ i ∈ Finset.Icc q.1 q.2, F i) = Int.fract (∑ i ∈ Finset.Icc a b, F i)
  by_cases h1 : a = 1
  · subst h1
    by_cases hb1 : b = 1
    · subst hb1
      exact ⟨(1, 1), mem 1 1 le_rfl ha.2 le_rfl hb.2 (Or.inl rfl), rfl⟩
    · refine ⟨(2, b), mem 2 b (by norm_num) (by omega) hb.1 hb.2
        (Or.inr ⟨le_rfl, by omega, by simp, by simp, by simp⟩), ?_⟩
      show Int.fract (∑ i ∈ Finset.Icc 2 b, F i) = Int.fract (∑ i ∈ Finset.Icc 1 b, F i)
      rw [s1b b hb.1, Int.fract_add_one]
  · by_cases e1 : (a, b) = (5, 5)
    · simp only [Prod.mk.injEq] at e1
      obtain ⟨rfl, rfl⟩ := e1
      refine ⟨(2, 6), mem 2 6 (by norm_num) (by omega) (by norm_num) (by omega)
        (Or.inr ⟨le_rfl, by norm_num, by simp, by simp, by simp⟩), ?_⟩
      show Int.fract (∑ i ∈ Finset.Icc 2 6, F i) = Int.fract (∑ i ∈ Finset.Icc 5 5, F i)
      rw [s26, s55, Int.fract_add_one]
    by_cases e2 : (a, b) = (18, 18)
    · simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      refine ⟨(2, 5), mem 2 5 (by norm_num) (by omega) (by norm_num) (by omega)
        (Or.inr ⟨le_rfl, by norm_num, by simp, by simp, by simp⟩), ?_⟩
      show Int.fract (∑ i ∈ Finset.Icc 2 5, F i) = Int.fract (∑ i ∈ Finset.Icc 18 18, F i)
      rw [s25, s1818, Int.fract_add_one]
    by_cases e3 : (a, b) = (6, 18)
    · simp only [Prod.mk.injEq] at e3
      obtain ⟨rfl, rfl⟩ := e3
      refine ⟨(2, 17), mem 2 17 (by norm_num) (by omega) (by norm_num) (by omega)
        (Or.inr ⟨le_rfl, by norm_num, by simp, by simp, by simp⟩), ?_⟩
      show Int.fract (∑ i ∈ Finset.Icc 2 17, F i) = Int.fract (∑ i ∈ Finset.Icc 6 18, F i)
      rw [s217, Int.fract_add_one]
    · exact ⟨(a, b), mem a b ha.1 ha.2 hb.1 hb.2
        (Or.inr ⟨by omega, hab, e1, e2, e3⟩), rfl⟩
