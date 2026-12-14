import OMAReductions.R_oeis_a182755_R1
import Mathlib

namespace A182755H2

open OMA.S_oeis_a182755

theorem step (n : ℕ) : a (n + 3) = 90 * a (n + 1) := by
  first
    | rfl
    | simp [a]

theorem form : ∀ m : ℕ, a (2 * m + 1) = 90 ^ m ∧ a (2 * m + 2) = 35 * 90 ^ m
  | 0 => by
    constructor
    · rfl
    · rfl
  | m + 1 => by
    obtain ⟨h1, h2⟩ := form m
    constructor
    · rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, step (2 * m), h1, pow_succ]
      ring
    · rw [show 2 * (m + 1) + 2 = (2 * m + 1) + 3 by ring, step (2 * m + 1),
        show 2 * m + 1 + 1 = 2 * m + 2 by ring, h2, pow_succ]
      ring

end A182755H2

theorem OMA.solution : OMA.R_oeis_a182755_R1.H2 := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega, A182755H2.step k]
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have h1 := (A182755H2.form m).1
    have h2 := (A182755H2.form m).2
    rw [show m + m + 1 = 2 * m + 1 by ring, show m + m + 2 = 2 * m + 2 by ring, h1, h2]
    ring
  · subst hm
    have h1 := (A182755H2.form m).2
    have h2 := (A182755H2.form (m + 1)).1
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring,
      show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, h1, h2, pow_succ]
    ring
