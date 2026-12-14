import OMAReductions.R_oeis_a060064_R2
import Mathlib

open OMA.S_oeis_a060064 (a)

theorem OMA.solution : OMA.R_oeis_a060064_R2.H1 := by
  intro b n hn hfirst horder hnonprime
  have starts (k : ℕ) : k + 1 ≤ n → a (k + 1) ≤ b (k + 1) := by
    induction k with
    | zero =>
      intro _
      exact hfirst
    | succ k ih =>
      intro hk
      have hprev := ih (by omega : k + 1 ≤ n)
      have hnext := horder (k + 1) (by omega) (by omega)
      rw [a]
      apply Nat.sInf_le
      exact ⟨by omega, hnonprime (k + 2) (by omega) (by omega)⟩
  cases n with
  | zero => omega
  | succ k => exact starts k le_rfl
