import OMAStatements.S_oeis_a289027

open OMA.S_oeis_a289027

private theorem startsWithZeros (k : ℕ) : ∃ t, iter k = 0 :: 0 :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨1 :: 0 :: step t, by simp only [iter, ht, step]⟩

private theorem frozenLetter (i v : ℕ) (hv : ∀ k ≥ 1, (iter k).getD i 0 = v) : W i = v := by
  classical
  have h : ∃ w K : ℕ, ∀ k : ℕ, K ≤ k → (iter k).getD i 0 = w := ⟨v, 1, hv⟩
  unfold W
  rw [dif_pos h]
  obtain ⟨K, hK⟩ := Classical.choose_spec h
  exact (hK (K + 1) (by omega)).symm.trans (hv (K + 1) (by omega))

private theorem firstLetters (i : ℕ) (hi : i < 3) : W i = [0, 0, 1].getD i 0 := by
  apply frozenLetter
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ t : ℕ, k = t + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t, ht⟩ := startsWithZeros k
  interval_cases i <;> simp [iter, ht, step]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a289027.main) := by
  classical
  intro h
  have hp : W 2 = 1 := firstLetters 2 (by decide)
  have hc : Nat.count (fun i => W i = 1) 2 = 0 := by
    have h0 := firstLetters 0 (by decide)
    have h1 := firstLetters 1 (by decide)
    norm_num [Nat.count_succ, h0, h1]
  have ht := Nat.nth_count (p := fun i => W i = 1) hp
  rw [hc] at ht
  have ha : a 1 = 3 := by
    change Nat.nth (fun i => W i = 1) 0 + 1 = 3
    rw [ht]
  have H := (h.2 1 (by decide)).2
  rw [ha] at H
  norm_num at H <;> linarith