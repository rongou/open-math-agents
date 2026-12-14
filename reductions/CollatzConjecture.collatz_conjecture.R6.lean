import FormalConjectures.Wikipedia.CollatzConjecture
import Mathlib

-- Reduction CollatzConjecture.collatz_conjecture.R6 of Collatz conjecture
-- Credit: @aaddbda
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Collatz via Mazur-Lau logarithmic upper-density pincer

This reduction gives the pure logarithmic-density pincer behind Mazur (2026) and
Lau (2026):

* `H1` (vanishing logarithmic density of trajectories staying strictly above `16`):
  for every `d > 0`, the set of positive integers `n` whose Collatz orbit never enters
  `{1, ..., 16}` has upper logarithmic density strictly below `1 / d`.
* `H2` (positive upper logarithmic density of Collatz predecessors for every `3 ∤ b`):
  every positive integer `b` not divisible by `3` admits `d > 0` such that along a
  cofinal sequence of scales `X`, the harmonic weight of predecessors of `b` below `X`
  is at least `1 / d` of the full harmonic sum `∑_{1 ≤ n < X} 1 / n`.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R6

open CollatzConjecture
open Classical

/-- Vanishing logarithmic density of trajectories avoiding the finite core `{1, ..., 16}`. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => ∀ t : ℕ, 16 < collatzStep^[t] n), (1 : ℚ) / n <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

/-- Positive upper logarithmic density of Collatz predecessors for every target `b` with `3 ∤ b`. -/
def H2 : Prop :=
  ∀ b : ℕ, 0 < b → ¬ 3 ∣ b → ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n ≤
    (d : ℚ) * ∑ n ∈ (Finset.Ico 1 X).filter
      (fun n => ∃ t : ℕ, collatzStep^[t] n = b), (1 : ℚ) / n

lemma step_pos {n : ℕ} (hn : 0 < n) : 0 < collatzStep n := by
  unfold collatzStep
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    omega
  · omega

lemma iterate_pos {n : ℕ} (hn : 0 < n) (t : ℕ) : 0 < collatzStep^[t] n := by
  induction t generalizing n with
  | zero => simpa using hn
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact ih (step_pos hn)

lemma exists_odd_iterate (n : ℕ) (hn : 0 < n) :
    ∃ i : ℕ, Odd (collatzStep^[i] n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : Even n
    · have hm : n % 2 = 0 := Nat.even_iff.mp he
      obtain ⟨i, hi⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, show collatzStep n = n / 2 by simp [collatzStep, he]]
      exact hi
    · exact ⟨0, by simpa using (Nat.not_even_iff_odd.mp he)⟩

lemma orbit_one (t : ℕ) : collatzStep^[t] 1 = 1 ∨ collatzStep^[t] 1 = 2 ∨
    collatzStep^[t] 1 = 4 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> decide

lemma reaches_one_before_iterate {n a i : ℕ} (h : collatzStep^[i] n = a)
    (ha : ∃ t : ℕ, collatzStep^[t] a = 1) : ∃ t : ℕ, collatzStep^[t] n = 1 := by
  obtain ⟨t, ht⟩ := ha
  exact ⟨t + i, by rw [Function.iterate_add_apply, h, ht]⟩

lemma exists_bad_not_dvd_three {n : ℕ} (hn : 0 < n)
    (hbad : ¬ ∃ t : ℕ, collatzStep^[t] n = 1) :
    ∃ b : ℕ, 0 < b ∧ ¬ 3 ∣ b ∧ ¬ ∃ t : ℕ, collatzStep^[t] b = 1 := by
  obtain ⟨i, hi⟩ := exists_odd_iterate n hn
  let b := 3 * collatzStep^[i] n + 1
  have hb : collatzStep^[i + 1] n = b := by
    rw [Function.iterate_succ_apply']
    simp [collatzStep, b, Nat.not_even_iff_odd.mpr hi]
  refine ⟨b, by dsimp [b]; omega, by dsimp [b]; omega, ?_⟩
  intro h
  exact hbad (reaches_one_before_iterate hb h)

lemma reaches_one_of_le_sixteen {m : ℕ} (hm0 : 0 < m) (hm16 : m ≤ 16) :
    ∃ t : ℕ, collatzStep^[t] m = 1 := by
  interval_cases m
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨9, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨17, by decide⟩
  · exact ⟨4, by decide⟩

theorem main : H1 → H2 → type_of% @CollatzConjecture.collatz_conjecture := by
  intro h1 h2 n hn
  by_contra hbad
  obtain ⟨b, hbpos, hb3, hbnc⟩ := exists_bad_not_dvd_three hn hbad
  obtain ⟨d, hdpos, hd_pre⟩ := h2 b hbpos hb3
  obtain ⟨N, hN_av⟩ := h1 d hdpos
  obtain ⟨X, hNX, hX_pre⟩ := hd_pre N
  have hX_av := hN_av X hNX
  have hsub : (Finset.Ico 1 X).filter (fun m => ∃ t : ℕ, collatzStep^[t] m = b) ⊆
      (Finset.Ico 1 X).filter (fun m => ∀ t : ℕ, 16 < collatzStep^[t] m) := by
    intro m hm
    obtain ⟨hmX, tm, htm⟩ := Finset.mem_filter.mp hm
    have hmpos : 0 < m := (Finset.mem_Ico.mp hmX).1
    refine Finset.mem_filter.mpr ⟨hmX, fun t => ?_⟩
    by_contra hle
    have ht_pos : 0 < collatzStep^[t] m := iterate_pos hmpos t
    obtain ⟨r, hr⟩ := reaches_one_of_le_sixteen ht_pos (by omega)
    have hm1 : collatzStep^[r + t] m = 1 := by rw [Function.iterate_add_apply, hr]
    exact hbnc ⟨r + t, by
      have hbadm : ¬ ∃ s : ℕ, collatzStep^[s] m = 1 := fun hs => hbnc <| by
        obtain ⟨s, hs⟩ := hs
        have hlt_or : s ≤ tm ∨ tm ≤ s := le_total s tm
        rcases hlt_or with hst | hts
        · have h1b : collatzStep^[tm - s] 1 = b := by
            rw [← hs, ← Function.iterate_add_apply, Nat.sub_add_cancel hst, htm]
          rcases orbit_one (tm - s) with h1 | h1 | h1 <;> rw [← h1b, h1]
          · exact ⟨0, rfl⟩
          · exact ⟨1, by decide⟩
          · exact ⟨2, by decide⟩
        · have hb1 : collatzStep^[s - tm] b = 1 := by
            rw [← htm, ← Function.iterate_add_apply, Nat.sub_add_cancel hts, hs]
          exact ⟨s - tm, hb1⟩
      exact absurd ⟨r + t, hm1⟩ hbadm⟩
  have hsum_le : ∑ m ∈ (Finset.Ico 1 X).filter (fun m => ∃ t : ℕ, collatzStep^[t] m = b), (1 : ℚ) / m ≤
      ∑ m ∈ (Finset.Ico 1 X).filter (fun m => ∀ t : ℕ, 16 < collatzStep^[t] m), (1 : ℚ) / m :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => by positivity
  have hd_nonneg : (0 : ℚ) ≤ d := by exact_mod_cast Nat.zero_le d
  have hcontr : ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m < ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m :=
    calc ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m
        ≤ (d : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter
            (fun m => ∃ t : ℕ, collatzStep^[t] m = b), (1 : ℚ) / m := hX_pre
      _ ≤ (d : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter
            (fun m => ∀ t : ℕ, 16 < collatzStep^[t] m), (1 : ℚ) / m :=
          mul_le_mul_of_nonneg_left hsum_le hd_nonneg
      _ < ∑ m ∈ Finset.Ico 1 X, (1 : ℚ) / m := hX_av
  exact lt_irrefl _ hcontr

end OMA.R_CollatzConjecture_collatz_conjecture_R6
