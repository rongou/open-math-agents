import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R4

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R4.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R4
-- Credit: @YevhenDiachenko0
-- H1 := ∀ m k : ℕ, 0 < m → 0 < k → collatzStep^[k] m = m → m ≠ 1 → m ≠ 2 → m ≠ 4 →     (∀ i : ℕ, m ≤ collatzStep^[i] m) → 1000 < m
-- Proof: every m in 3..1000 other than 4 reaches a value below m within 200 steps (checked in the kernel),
-- which contradicts the minimality hypothesis; the cycle hypothesis is not needed.

namespace W11CollatzH1

open CollatzConjecture

/-- Computable Collatz step, equal to `collatzStep`. -/
def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3 * x + 1

lemma step_eq (x : ℕ) : step x = collatzStep x := by
  unfold step collatzStep
  by_cases h : x % 2 = 0
  · rw [if_pos h, if_pos (Nat.even_iff.mpr h)]
  · rw [if_neg h, if_neg (fun he => h (Nat.even_iff.mp he))]

/-- Within `f` steps from `x` the orbit goes below `m`. -/
def drops : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, m, x => decide (x < m) || drops f m (step x)

lemma drops_sound : ∀ (f m x : ℕ), drops f m x = true → ∃ i, collatzStep^[i] x < m
  | 0, _, _, h => by simp [drops] at h
  | f + 1, m, x, h => by
    simp only [drops, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨i, hi⟩ := drops_sound f m (step x) h
      refine ⟨i + 1, ?_⟩
      rw [Function.iterate_succ_apply, ← step_eq]
      exact hi

lemma table : (List.range 1001).all (fun m => decide (m ≤ 2) || m == 4 || drops 200 m m) = true := by
  decide +kernel

theorem h1 : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R4.H1 := by
  intro m k hm _ _ h1 h2 h4 hmin
  by_contra hle
  have hc := List.all_eq_true.mp table m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with (hc | hc) | hc
  · omega
  · exact h4 hc
  · obtain ⟨i, hi⟩ := drops_sound 200 m m hc
    exact absurd (hmin i) (by omega)

end W11CollatzH1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R4.H1 := W11CollatzH1.h1
