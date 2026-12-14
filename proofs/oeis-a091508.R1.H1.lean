import OMAReductions.R_oeis_a091508_R1

-- Step oeis-a091508.R1.H1: hypothesis H1 of reduction oeis-a091508.R1
-- Credit: @MMace31
-- H1 := ∀ n : ℕ, n ≤ 300 → 0 < n → ∃ j : ℕ, b n j = 1
-- Every orbit with 1 ≤ n ≤ 300 reaches 1 within 135 steps (checked numerically). The kernel runs an
-- iterative Bool version of the recursion, which is linked to b by reach_spec.

namespace OMA.A091508H1

open OMA.S_oeis_a091508

/-- One step of the recursion, from b(i+1) to b(i+2). -/
def stepf (i x : ℕ) : ℕ :=
  if Nat.gcd (i + 2) x = 1 then x + (i + 2) else x / Nat.gcd (i + 2) x

/-- Whether the orbit, currently at value `x` at index `i`, hits 1 within `t` more steps. -/
def reach (x i : ℕ) : ℕ → Bool
  | 0 => x == 1
  | t + 1 => x == 1 || reach (stepf i x) (i + 1) t

theorem reach_spec (n : ℕ) : ∀ t i, reach (b n i) i t = true → ∃ j, b n j = 1 := by
  intro t
  induction t with
  | zero =>
    intro i h
    exact ⟨i, by simpa [reach] using h⟩
  | succ t ih =>
    intro i h
    simp only [reach, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨i, h⟩
    · exact ih (i + 1) h

theorem checked : ∀ n, n < 301 → 0 < n → reach n 0 140 = true := by
  decide +kernel

end OMA.A091508H1

theorem OMA.solution : OMA.R_oeis_a091508_R1.H1 := by
  intro n hn hpos
  exact OMA.A091508H1.reach_spec n 140 0 (OMA.A091508H1.checked n (by omega) hpos)
