import OMAStatements.S_mo_199108

open OMA.S_mo_199108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_199108.main) := by
  intro h
  obtain ⟨f, hf, hlim⟩ := h
  obtain ⟨k, hk, t, ht, hgt⟩ :=
    hlim 1 1 0 (by norm_num) (by norm_num) (by norm_num)
      (1 / 2 : ℝ) (by norm_num)
  simp only [Nat.mul_one, Nat.mul_zero] at hgt
  have hu : upper k k 0 t = 0 := by
    unfold upper
    apply Finset.sum_eq_zero
    intro i _
    split_ifs with h
    · cases i with
      | zero =>
          simp only [Nat.cast_zero, zero_div, zero_add] at h
          linarith
      | succ i =>
          rw [Nat.choose_eq_zero_of_lt (Nat.zero_lt_succ i)]
          simp
    · rfl
  have hbound := (hf k k 0 hk (le_refl k) (Nat.zero_le k) t ht).1
  have hnonpos : f k k 0 t ≤ 0 := by
    rwa [hu] at hbound
  norm_num at hgt
  linarith
