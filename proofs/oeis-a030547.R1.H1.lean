import OMAReductions.R_oeis_a030547_R1
import Mathlib

/-!
Step `oeis-a030547.R1.H1`: every `1 ≤ n < 196` reaches a decimal palindrome under
Reverse-Then-Add. `Nat.digits 10 n` is rewritten to a fuel-bounded digit function `dF n n`
that the kernel evaluates, and a Boolean search (`palB`, at most 30 steps) is checked by
`decide +kernel` for every `n < 196`.
-/

namespace OMA.A030547Small

open OMA.S_oeis_a030547

/-- Little-endian decimal digits with explicit fuel. -/
def dF : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: dF f (n / 10)

theorem digits_eq : ∀ f n, n ≤ f → Nat.digits 10 n = dF f n := by
  intro f
  induction f with
  | zero =>
    intro n hn
    obtain rfl : n = 0 := by omega
    simp [dF]
  | succ f ih =>
    intro n hn
    by_cases h0 : n = 0
    · subst h0
      simp [dF]
    · rw [Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0), ih (n / 10) (by omega)]
      show _ = (if n = 0 then [] else n % 10 :: dF f (n / 10))
      rw [if_neg h0]

/-- Reverse-Then-Add through `dF`. -/
def rta (n : ℕ) : ℕ := n + Nat.ofDigits 10 (dF n n).reverse

theorem rta_eq (n : ℕ) : reverseThenAdd n = rta n := by
  unfold reverseThenAdd reverseDigits rta
  rw [digits_eq n n le_rfl]

theorem pal_of (m : ℕ) (h : dF m m = (dF m m).reverse) : isDecimalPalindrome m := by
  unfold isDecimalPalindrome
  rw [digits_eq m m le_rfl]
  exact h

/-- Boolean palindrome test. -/
def isPalB (m : ℕ) : Bool := dF m m == (dF m m).reverse

/-- Some iterate within `f` further steps is a palindrome. -/
def palB : ℕ → ℕ → Bool
  | 0, m => isPalB m
  | f + 1, m => isPalB m || palB f (rta m)

theorem palB_sound : ∀ f m, palB f m = true → reachesPalindrome m := by
  intro f
  induction f with
  | zero =>
    intro m h
    exact ⟨0, pal_of m (by simpa [palB, isPalB] using h)⟩
  | succ f ih =>
    intro m h
    simp only [palB, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, pal_of m (by simpa [isPalB] using h)⟩
    · obtain ⟨k, hk⟩ := ih _ h
      refine ⟨k + 1, ?_⟩
      show isDecimalPalindrome (iterate k (reverseThenAdd m))
      rw [rta_eq]
      exact hk

theorem table : ∀ n < 196, 1 ≤ n → palB 30 n = true := by
  decide +kernel

end OMA.A030547Small

theorem OMA.solution : OMA.R_oeis_a030547_R1.H1 := fun n h1 h2 =>
  OMA.A030547Small.palB_sound 30 n (OMA.A030547Small.table n h2 h1)
