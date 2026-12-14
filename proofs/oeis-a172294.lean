import OMAStatements.S_oeis_a172294

open OMA.S_oeis_a172294

private lemma radius_eq_iff {n r : ℕ} (hr : 0 < r) :
    radius n = r ↔ shellStart r ≤ n ∧ n < shellStart (r + 1) := by
  simp only [radius, shellStart, ← Nat.le_sqrt', ← Nat.sqrt_lt']
  omega

private lemma shell_width {r : ℕ} (hr : 0 < r) :
    shellStart (r + 1) = shellStart r + 8 * r := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, r = k + 1 := ⟨r - 1, by omega⟩
  unfold shellStart
  rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 3 by omega,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  ring

private lemma spiral_at_offset {r t : ℕ} (hr : 0 < r) (ht : t < 8 * r) :
    spiralPosition (shellStart r + t) = shellPosition r t := by
  have hs : 0 < shellStart r := pow_pos (by omega : 0 < 2 * r - 1) _
  have hrad : radius (shellStart r + t) = r :=
    (radius_eq_iff hr).2 ⟨by omega, by rw [shell_width hr]; omega⟩
  rw [spiralPosition, if_neg (by omega), hrad, Nat.add_sub_cancel_left]

private lemma adjacent_in_shell (r t : ℕ) :
    adjacent (shellPosition r t) (shellPosition r (t + 1)) := by
  unfold adjacent shellPosition
  split_ifs <;> omega

private lemma adjacent_between_shells {r : ℕ} (hr : 0 < r) :
    adjacent (shellPosition r (8 * r - 1)) (shellPosition (r + 1) 0) := by
  unfold adjacent shellPosition
  split_ifs <;> omega

private lemma adjacent_succ (n : ℕ) :
    adjacent (spiralPosition n) (spiralPosition (n + 1)) := by
  by_cases hn : n = 0
  · subst n
    unfold adjacent
    decide
  generalize hrad : radius n = r
  have hr : 0 < r := by
    have hs := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hn)
    unfold radius at hrad
    omega
  obtain ⟨hstart, hend⟩ := (radius_eq_iff hr).mp hrad
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hstart
  rw [shell_width hr] at hend
  have ht : t < 8 * r := by omega
  rw [spiral_at_offset hr ht]
  by_cases h : t + 1 < 8 * r
  · rw [Nat.add_assoc, spiral_at_offset hr h]
    exact adjacent_in_shell r t
  · have hs : shellStart r + t + 1 = shellStart (r + 1) + 0 := by
      rw [shell_width hr]
      omega
    rw [hs, spiral_at_offset (by omega : 0 < r + 1) (by omega : 0 < 8 * (r + 1)),
      show t = 8 * r - 1 by omega]
    exact adjacent_between_shells hr

theorem OMA.solution : type_of% @OMA.S_oeis_a172294.main := by
  intro hj
  apply Set.infinite_of_forall_exists_gt
  intro a
  obtain ⟨n, hn, hgt⟩ := hj.exists_gt (a + 1)
  let p := n - 1
  have hp : p + 1 = n := by dsimp [p]; omega
  have hprev : adjacent (spiralPosition n) (spiralPosition p) := by
    have h := adjacent_succ p
    rw [hp] at h
    unfold adjacent at h ⊢
    grind
  have hnext : adjacent (spiralPosition n) (spiralPosition (p + 2)) := by
    rw [show p + 2 = n + 1 by omega]
    exact adjacent_succ n
  exact ⟨p, ⟨hn p hprev, hn (p + 2) hnext⟩, by dsimp [p]; omega⟩
