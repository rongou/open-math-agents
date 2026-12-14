import OMAReductions.R_mo_304251_R2
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Step H1 of reduction mo-304251.R2: the case k = 2.
Credit: @bigdegenenergy.

For m = n + 3 the bracket B = C(n+6,7) - 8 C(n+7,7) + C(n+8,7) satisfies
7 B = - C(n+6,5) * n * (n+8), so it vanishes only at n = 0 (m = 3); m = 2 is checked directly.
-/

theorem OMA.solution : OMA.R_mo_304251_R2.H1 := by
  intro m hm
  rcases Nat.lt_or_ge m 3 with h | h
  · have hm2 : m = 2 := by omega
    subst hm2
    simp [OMA.S_mo_304251.racahSum, Finset.sum_range_succ, Nat.choose]
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    have hs : OMA.S_mo_304251.racahSum 2 (n + 3) =
        (-1 : ℤ) ^ (n + 1) * (((n+6).choose 7 : ℤ) - 8 * ((n+7).choose 7 : ℤ)
          + ((n+8).choose 7 : ℤ)) := by
      simp only [OMA.S_mo_304251.racahSum, Finset.sum_range_succ, Finset.sum_range_zero]
      have e0 : 2 + (n + 3) + 0 + 1 = n + 6 := by omega
      have e1 : 2 + (n + 3) + 1 + 1 = n + 7 := by omega
      have e2 : 2 + (n + 3) + 2 + 1 = n + 8 := by omega
      have e3 : 3 * 2 + 1 = 7 := by norm_num
      rw [e2, e1, e0, e3]
      simp
      ring
    have p1 : (n+7).choose 7 = (n+6).choose 6 + (n+6).choose 7 := Nat.choose_succ_succ (n+6) 6
    have p2 : (n+7).choose 6 = (n+6).choose 5 + (n+6).choose 6 := Nat.choose_succ_succ (n+6) 5
    have p3 : (n+8).choose 7 = (n+7).choose 6 + (n+7).choose 7 := Nat.choose_succ_succ (n+7) 6
    have h1 : (n+6).choose 6 * 6 = (n+6).choose 5 * (n+1) := by
      rw [show n + 1 = n + 6 - 5 by omega]; exact Nat.choose_succ_right_eq (n+6) 5
    have h2 : (n+6).choose 7 * 7 = (n+6).choose 6 * n := by
      have := Nat.choose_succ_right_eq (n+6) 6
      rw [show n + 6 - 6 = n by omega] at this
      exact this
    have apos : 0 < (n+6).choose 5 := Nat.choose_pos (by omega)
    have key : (7 : ℤ) * (((n+6).choose 7 : ℤ) - 8 * ((n+7).choose 7 : ℤ)
          + ((n+8).choose 7 : ℤ)) = - ((n+6).choose 5 : ℤ) * n * (n + 8) := by
      have q1 : ((n+7).choose 7 : ℤ) = ((n+6).choose 6 : ℤ) + ((n+6).choose 7 : ℤ) := by
        exact_mod_cast p1
      have q2 : ((n+7).choose 6 : ℤ) = ((n+6).choose 5 : ℤ) + ((n+6).choose 6 : ℤ) := by
        exact_mod_cast p2
      have q3 : ((n+8).choose 7 : ℤ) = ((n+7).choose 6 : ℤ) + ((n+7).choose 7 : ℤ) := by
        exact_mod_cast p3
      have r1 : ((n+6).choose 6 : ℤ) * 6 = ((n+6).choose 5 : ℤ) * ((n : ℤ) + 1) := by
        exact_mod_cast h1
      have r2 : ((n+6).choose 7 : ℤ) * 7 = ((n+6).choose 6 : ℤ) * (n : ℤ) := by
        exact_mod_cast h2
      linear_combination 7 * q3 + 7 * q2 - 49 * q1 - 6 * r2 - ((n : ℤ) + 7) * r1
    rw [hs]
    constructor
    · intro h0
      have hb : ((n+6).choose 7 : ℤ) - 8 * ((n+7).choose 7 : ℤ) + ((n+8).choose 7 : ℤ) = 0 := by
        rcases mul_eq_zero.mp h0 with h' | h'
        · exact absurd h' (pow_ne_zero _ (by norm_num))
        · exact h'
      rw [hb, mul_zero] at key
      have ha : (0 : ℤ) < ((n+6).choose 5 : ℤ) := by exact_mod_cast apos
      have : ((n+6).choose 5 : ℤ) * ((n : ℤ) * (n + 8)) = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · rcases mul_eq_zero.mp h' with h'' | h''
        · have : n = 0 := by exact_mod_cast h''
          omega
        · have : (0 : ℤ) ≤ n := by positivity
          linarith
    · intro h3
      have hn : n = 0 := by omega
      subst hn
      simp [Nat.choose]
