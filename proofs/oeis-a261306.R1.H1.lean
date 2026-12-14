import OMAReductions.R_oeis_a261306_R1
import Mathlib

/-! Step H1 of oeis-a261306.R1: for `1 ≤ n`, `n ≤ 3000`, `a n = 0` implies `6 * n + 5` prime.
One kernel pass (`run`) walks `a n` for `1 ≤ n ≤ 3000` with the defining recurrence (`a_succ`) and checks
`a n ≠ 0`, `n ≤ 0` or `6 * n + 5` prime (trial division `isPB` ↔ `Nat.Prime`). -/

namespace OMA.A261306H1

open OMA.S_oeis_a261306

def isPB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (Nat.sqrt n - 1)).all (fun d => n % d != 0)

theorem isPB_iff (n : ℕ) : isPB n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hms hdvd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hdvd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m ⟨hm, hm2⟩ hmod => h m hm (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

def nx (x n : ℕ) : ℕ := Int.natAbs ((x : ℤ) - (Nat.gcd x (6 * n + 5) : ℤ))

theorem a_succ (n : ℕ) (hn : n ≠ 0) : a (n + 1) = nx (a n) n := by
  rw [a, if_neg hn]
  rfl

def okn (n x : ℕ) : Bool := (x != 0) || decide (n ≤ 0) || isPB (6 * n + 5)

def run : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, x => okn n x && run k (n + 1) (nx x n)

theorem run_sound : ∀ k n, 1 ≤ n → run k n (a n) = true → ∀ m, n ≤ m → m < n + k → 0 < m →
    a m = 0 → (6 * m + 5).Prime := by
  intro k
  induction k with
  | zero => intro n _ _ m h1 h2; omega
  | succ k ih =>
    intro n hn h m h1 h2 h3 h4
    simp only [run, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      have h5 := h.1
      simp only [okn, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h5
      rcases h5 with (h5 | h5) | h5
      · exact absurd h4 h5
      · omega
      · exact (isPB_iff _).mp h5
    · have h' : run k (n + 1) (a (n + 1)) = true := by
        rw [a_succ n (by omega)]
        exact h.2
      exact ih (n + 1) (by omega) h' m (by omega) (by omega) h3 h4

set_option maxRecDepth 100000 in
theorem run_ok : run 3000 1 1 = true := by
  decide +kernel

theorem step : OMA.R_oeis_a261306_R1.H1 := by
  intro n h1 h2 h3
  have h : run 3000 1 (a 1) = true := run_ok
  exact run_sound 3000 1 le_rfl h n (by omega) (by omega) (by omega) h3

end OMA.A261306H1

theorem OMA.solution : OMA.R_oeis_a261306_R1.H1 := OMA.A261306H1.step
