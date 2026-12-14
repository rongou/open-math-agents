import OMAStatements.S_mo_143308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_143308.main := by
  intro m hm hev
  obtain ⟨r, rfl⟩ := hev
  have hr : (r + r) / 2 = r := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [hr, Finset.mem_Icc] at hk
    have hmod : ∀ j < r + r, ((2 * k + (r + r) - j) % (r + r) = 0 ↔ j = 2 * k) := by
      intro j hj
      rcases le_or_gt j (2 * k) with h | h
      · have e : 2 * k + (r + r) - j = (2 * k - j) + (r + r) := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    set c : ℂ := (2 - ((r + r : ℕ) : ℂ)) / 2 - 1 with hc
    have hf : ∀ j ∈ Finset.range (r + r),
        (if j = 0 then (2 - ((r + r : ℕ) : ℂ)) / 2 else 1) *
          (if (2 * k + (r + r) - j) % (r + r) = 0 then (2 - ((r + r : ℕ) : ℂ)) / 2 else 1) =
        1 + (if j = 0 then c else 0) + (if j = 2 * k then c else 0) := by
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [hmod j hj]
      have hk0 : k ≠ 0 := by omega
      by_cases h0 : j = 0
      · subst h0
        have : (0:ℕ) ≠ 2 * k := by omega
        simp [this, hc]
        try ring
      · by_cases h2 : j = 2 * k
        · subst h2
          simp [hk0, hc]
          try ring
        · simp [h0, h2]
    rw [Finset.sum_congr rfl hf]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    have h0m : 0 ∈ Finset.range (r + r) := Finset.mem_range.mpr (by omega)
    have h2m : 2 * k ∈ Finset.range (r + r) := Finset.mem_range.mpr (by omega)
    simp only [h0m, h2m, if_true, Finset.sum_const, Finset.card_range, hc]
    push_cast
    ring
  · intro k hk
    rw [hr, Finset.mem_Icc] at hk
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1 : k ≠ 0 := by omega
    have h2 : r + r - k ≠ 0 := by omega
    simp [h1, h2]
  · rw [hr, Nat.mod_eq_of_lt (by omega)]
    have h1 : r ≠ 0 := by omega
    simp [h1]
  · intro k hk
    rw [hr, Finset.mem_Icc] at hk
    rw [hr, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have h1 : k ≠ 0 := by omega
    have h2 : r + k ≠ 0 := by omega
    have h3 : 2 * k ≠ 0 := by omega
    simp [h1, h2, h3]
  · simp
