import OMAReductions.R_oeis_a340420_R1
import Mathlib

-- Step oeis-a340420.R1.H1: every orbit from n <= 100 reaches 1 within 36 steps (kernel computation).

open OMA.S_oeis_a340420 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a340420_R1.H1 := by
  have key : ∀ n < 101, 1 ≤ n → ∃ k < 37, step^[k] n = 1 := by decide +kernel
  intro n hn h1
  obtain ⟨k, -, hk⟩ := key n (by omega) h1
  exact ⟨k, hk⟩
