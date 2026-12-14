import OMAStatements.S_oeis_a078522

/-!
Carry the next area as part of the induction invariant.
Writing u = x + m, the Pell step (u,z) ↦ (3u + 2z, 4u + 3z)
preserves z² - 2u² = 2m². Twice the area is u² - m².
-/
open OMA.S_oeis_a078522 in
theorem OMA.solution : type_of% @OMA.S_oeis_a078522.main := by
  intro m i
  let f (x z : ℕ) := 3 * x + 2 * z + 2 * m
  let A (x : ℕ) : ℤ := ((x * (x + 2 * m) : ℕ) : ℤ)
  suffices ∃ x z : ℕ, x ^ 2 + (x + 2 * m) ^ 2 = z ^ 2 ∧
      A x = 2 * p m i ∧ A (f x z) = 2 * p m (i + 1) by
    obtain ⟨x, z, h, a, _⟩ := this
    exact ⟨x, z, h, a⟩
  induction i with
  | zero =>
    refine ⟨0, 2 * m, by simp, by simp [A, p], ?_⟩
    simp [A, f, p]
    ring
  | succ i ih =>
    obtain ⟨x, z, h, a, b⟩ := ih
    refine ⟨f x z, 4 * x + 3 * z + 4 * m, ?_, b, ?_⟩
    · dsimp [f]
      nlinarith only [h]
    · rw [show i.succ + 1 = i + 2 from rfl, p]
      zify at h
      dsimp [A, f] at a b ⊢
      linear_combination 34 * b - a - 8 * h
