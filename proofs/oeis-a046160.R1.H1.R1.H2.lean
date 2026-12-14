import OMAReductions.R_oeis_a046160_R1_H1_R1
import Mathlib

namespace OMA.Proof_oeis_a046160_H2

open OMA.S_oeis_a046160

private def unitRow (a : Fin 5) : Column := fun j => if j = a then 1 else 0

private def fire (u : Column) (i : Fin 5) : Column := fun j =>
  if j = i then -u i else u j + u i

private lemma fire_twice (u : Column) (i : Fin 5) : fire (fire u i) i = u := by
  funext j
  by_cases h : j = i <;> simp [fire, h]

private lemma fire_zero (u : Column) {i : Fin 5} (h : u i = 0) : fire u i = u := by
  funext j
  by_cases e : j = i <;> simp [fire, e, h]

private lemma braid (u : Column) {i j : Fin 5} (h : i ≠ j) :
    fire (fire (fire u i) j) i = fire (fire (fire u j) i) j := by
  funext k
  have hj : j ≠ i := Ne.symm h
  by_cases a : k = i <;> by_cases b : k = j <;> simp_all [fire] <;> ring

private inductive Asc (a : Fin 5) : ℕ → Column → Prop
  | base : Asc a 0 (unitRow a)
  | step {n u} (i : Fin 5) : Asc a n u → 0 < u i → Asc a (n + 1) (fire u i)

private lemma exchange (a : Fin 5) (n : ℕ) : ∀ (u : Column), Asc a n u →
    ∀ i, u i < 0 → ∃ t < n, Asc a t (fire u i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu i hi
    cases hu with
    | base => by_cases e : i = a <;> simp [unitRow, e] at hi
    | @step k v j hv hj =>
      by_cases he : j = i
      · subst j
        exact ⟨k, by omega, by simpa [fire_twice] using hv⟩
      · have neg : v i + v j < 0 := by simpa [fire, Ne.symm he] using hi
        have hvi : v i < 0 := by omega
        obtain ⟨t, ht, htv⟩ := ih k (by omega) v hv i hvi
        have hj' : fire v i j < 0 := by simpa [fire, he, add_comm] using neg
        obtain ⟨s, hs, hsv⟩ := ih t (by omega) (fire v i) htv j hj'
        have hpos : 0 < fire (fire v i) j i := by
          simp [fire, he, Ne.symm he]; omega
        have hpos' : 0 < fire (fire (fire v i) j) i j := by
          simp [fire, he, Ne.symm he]; omega
        refine ⟨s + 2, by omega, ?_⟩
        have hr := Asc.step j (Asc.step i hsv hpos) hpos'
        rw [braid v (Ne.symm he), fire_twice] at hr
        exact hr

private def rowAfter (a : Fin 5) : List (Fin 5) → Column
  | [] => unitRow a
  | i :: w => fire (rowAfter a w) i

private lemma accessible (a : Fin 5) (w : List (Fin 5)) : ∃ n, Asc a n (rowAfter a w) := by
  induction w with
  | nil => exact ⟨0, .base⟩
  | cons i w ih =>
    obtain ⟨n, hn⟩ := ih
    rcases lt_trichotomy (rowAfter a w i) 0 with h | h | h
    · obtain ⟨t, _, ht⟩ := exchange a n _ hn i h
      exact ⟨t, ht⟩
    · exact ⟨n, by simpa [rowAfter, fire_zero _ h] using hn⟩
    · exact ⟨n + 1, .step i hn h⟩

private def pair (u c : Column) : ℤ :=
  u 0 * c 0 + u 1 * c 1 + u 2 * c 2 + u 3 * c 3 + u 4 * c 4

private def total (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

private lemma pair_fire (u c : Column) (i : Fin 5) :
    pair (fire u i) c = pair u c + u i * (total c - 3 * c i) := by
  fin_cases i <;> simp +decide [pair, fire, total] <;> ring

private lemma dual (u c : Column) (i : Fin 5) : pair (fire u i) c = pair u (reflect c i) := by
  fin_cases i <;> simp +decide [pair, fire, reflect, Function.update] <;> ring

private lemma pair_unit (a : Fin 5) (c : Column) : pair (unitRow a) c = c a := by
  fin_cases a <;> simp +decide [unitRow, pair]

private lemma col_append (c : Column) (a b : List (Fin 5)) :
    columnAfter c (a ++ b) = columnAfter (columnAfter c b) a := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append, columnAfter, ih]

private lemma pair_after (a : Fin 5) (w : List (Fin 5)) (c : Column) :
    pair (rowAfter a w) c = columnAfter c w.reverse a := by
  induction w generalizing c with
  | nil => exact pair_unit a c
  | cons i w ih =>
    rw [rowAfter, dual, ih]
    rw [List.reverse_cons, col_append]
    rfl

private def debt (u : Column) : ℤ :=
  (if u 3 < 0 then 1 else 0) + (if u 4 < 0 then 1 else 0) +
  (if u 3 + u 4 < 0 then 1 else 0)

private lemma debt_bounds (u : Column) : 0 ≤ debt u ∧ debt u ≤ 3 := by
  unfold debt
  split_ifs <;> omega

private lemma debt_at_zero_cost (u : Column) (i : Fin 5) (hi : i = 3 ∨ i = 4) (h : 0 < u i) :
    debt (fire u i) = debt u + 1 := by
  rcases hi with rfl | rfl <;>
    simp +decide [debt, fire] <;> split_ifs <;> omega

private lemma depth_bound (a : Fin 5) {n : ℕ} {u : Column} (path : Asc a n u) :
    3 * (n : ℤ) ≤ 4 * (pair u bends - bends a) + 3 * debt u := by
  induction path with
  | base =>
    rw [pair_unit]
    have := debt_bounds (unitRow a)
    omega
  | @step n u i path h ih =>
    rw [Nat.cast_succ, pair_fire]
    by_cases hi : i = 3 ∨ i = 4
    · rw [debt_at_zero_cost u i hi h]
      have hz : total bends - 3 * bends i = 0 := by rcases hi with rfl | rfl <;> decide
      rw [hz]; omega
    · have b1 := debt_bounds u
      have b2 := debt_bounds (fire u i)
      fin_cases i <;> norm_num +decide [total, bends] at * <;> omega

private lemma word_of_asc {a : Fin 5} {n : ℕ} {u : Column} (h : Asc a n u) :
    ∃ w : List (Fin 5), w.length = n ∧ rowAfter a w = u := by
  induction h with
  | base => exact ⟨[], rfl, rfl⟩
  | step i _ _ ih =>
    obtain ⟨w, hw, rfl⟩ := ih
    exact ⟨i :: w, by simp [hw], rfl⟩

private lemma short_word (w : List (Fin 5)) (a : Fin 5) :
    ∃ v : List (Fin 5),
      3 * (v.length : ℤ) ≤ 4 * (columnAfter bends w a + 1) + 9 ∧
        columnAfter bends v a = columnAfter bends w a := by
  obtain ⟨n, path⟩ := accessible a w.reverse
  obtain ⟨v, hv, he⟩ := word_of_asc path
  have hb := depth_bound a path
  have hd := (debt_bounds (rowAfter a w.reverse)).2
  have low : -1 ≤ bends a := by fin_cases a <;> decide
  simp only [pair_after, List.reverse_reverse] at hb
  refine ⟨v.reverse, by rw [List.length_reverse, hv]; omega, ?_⟩
  rw [← pair_after, he, pair_after, List.reverse_reverse]

end OMA.Proof_oeis_a046160_H2

theorem OMA.solution : OMA.R_oeis_a046160_R1_H1_R1.H2 :=
  OMA.Proof_oeis_a046160_H2.short_word
