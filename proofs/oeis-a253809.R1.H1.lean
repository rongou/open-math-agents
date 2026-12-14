import OMAReductions.R_oeis_a253809_R1

open OMA.S_oeis_a253809

private def tbl (z : ℕ) : ℕ × ℕ :=
  if z = 5 then (1, 2) else if z = 13 then (1, 5) else (1, 1)

private lemma small : ∀ z, z < 26 → ∀ y, y < z + 1 → ∀ x, x < y + 1 →
    (0 < x ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z) → (x, y) = tbl z := by
  decide

theorem OMA.solution : OMA.R_oeis_a253809_R1.H1 := by
  intro x y x' y' z hz h h'
  obtain ⟨hx, hxy, hyz, he⟩ := h
  obtain ⟨hx', hxy', hyz', he'⟩ := h'
  have a := small z (by omega) y (by omega) x (by omega) ⟨hx, he⟩
  have b := small z (by omega) y' (by omega) x' (by omega) ⟨hx', he'⟩
  rw [← b] at a
  exact ⟨congrArg Prod.fst a, congrArg Prod.snd a⟩
