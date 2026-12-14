import OMAStatements.S_oeis_a090079
import Mathlib

open OMA.S_oeis_a090079 in
theorem OMA.solution : type_of% @OMA.S_oeis_a090079.main := by
  have Q : ∀ m b : ℕ, b ≤ 1 → (m = 0 → b = 1) →
      3 * Nat.ofDigits 2 ((Nat.digits 2 m).destutter' Ne b) + 2
        = 2 ^ (((Nat.digits 2 m).destutter' Ne b).length + 1) + b := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro b hb h0
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [h0 rfl]
      · have hd : Nat.digits 2 m = (m % 2) :: Nat.digits 2 (m / 2) :=
          Nat.digits_def' (by decide) hm
        rw [hd]
        by_cases hbc : b ≠ m % 2
        · rw [List.destutter'_cons_pos _ hbc]
          have h1 := ih (m / 2) (Nat.div_lt_self hm (by decide)) (m % 2) (by omega) (by omega)
          rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
          omega
        · rw [List.destutter'_cons_neg _ hbc]
          exact ih (m / 2) (Nat.div_lt_self hm (by decide)) b hb (by omega)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [a, reduced, runs]
  · have hd : Nat.digits 2 n = (n % 2) :: Nat.digits 2 (n / 2) :=
      Nat.digits_def' (by decide) hn
    have key := Q (n / 2) (n % 2) (by omega) (by omega)
    have ha : a n = Nat.ofDigits 2 ((Nat.digits 2 (n / 2)).destutter' Ne (n % 2)) := by
      simp [a, reduced, hd, List.destutter_cons']
    have hr : runs n = ((Nat.digits 2 (n / 2)).destutter' Ne (n % 2)).length := by
      simp [runs, reduced, hd, List.destutter_cons']
    rw [← ha, ← hr] at key
    have key' : 3 * (a n : ℤ) + 2 = 2 ^ (runs n + 1) + ((n % 2 : ℕ) : ℤ) := by
      exact_mod_cast key
    have hpar : (1 - (-1) ^ n) / 2 = ((n % 2 : ℕ) : ℤ) := by
      rcases Nat.even_or_odd n with h | h
      · rw [h.neg_one_pow, Nat.even_iff.mp h]; norm_num
      · rw [h.neg_one_pow, Nat.odd_iff.mp h]; norm_num
    omega

