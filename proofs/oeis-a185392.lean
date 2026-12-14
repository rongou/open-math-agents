import OMAStatements.S_oeis_a185392
import Mathlib

/-!
Since pi is irrational, cos m is never 0, sin m is not 0 for m > 0, and cos (2 m) is not 0, so
|cos m| and |sin m| differ. Hence f j and g k lie strictly between j and j + 1 (k > 0), which
settles every comparison with g n by comparing indices; the two filters are then Icc 1 n or
Ico 1 n, and the count is arithmetic.
-/

open OMA.S_oeis_a185392 in
theorem OMA.solution : type_of% @OMA.S_oeis_a185392.main := by
  have key : ∀ a b : ℤ, a ≠ 0 → (a : ℝ) * Real.pi ≠ b := by
    intro a b ha h
    apply irrational_pi.ne_rat ((b : ℚ) / a)
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    push_cast
    rw [eq_div_iff ha', ← h]
    ring
  have L1 : ∀ m : ℕ, Real.cos m ≠ 0 := by
    intro m h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp h
    apply key (2 * k + 1) (2 * m) (by omega)
    push_cast
    linear_combination (-2) * hk
  have L2 : ∀ m : ℕ, 0 < m → Real.sin m ≠ 0 := by
    intro m hm h
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
    rcases eq_or_ne k 0 with h0 | h0
    · subst h0
      apply (Nat.cast_ne_zero (R := ℝ)).mpr hm.ne'
      rw [← hk]
      simp
    · exact key k m h0 (by exact_mod_cast hk)
  have L3 : ∀ m : ℕ, |Real.cos m| ≠ |Real.sin m| := by
    intro m h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp
      (show Real.cos (2 * (m : ℝ)) = 0 by
        have h2 : Real.cos m ^ 2 = Real.sin m ^ 2 := by rw [← sq_abs, h, sq_abs]
        rw [Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (m : ℝ)])
    apply key (2 * k + 1) (4 * m) (by omega)
    push_cast
    linear_combination (-2) * hk
  have hfe : ∀ m : ℕ, f m = m + |Real.cos m| := fun _ => rfl
  have hge : ∀ m : ℕ, g m = m + |Real.sin m| := fun _ => rfl
  have hf1 : ∀ m : ℕ, (m : ℝ) < f m := by
    intro m
    have := abs_pos.mpr (L1 m)
    linarith [hfe m]
  have hf2 : ∀ m : ℕ, f m ≤ m + 1 := by
    intro m
    linarith [hfe m, Real.abs_cos_le_one (m : ℝ)]
  have hg0 : ∀ m : ℕ, (m : ℝ) ≤ g m := by
    intro m
    linarith [hge m, abs_nonneg (Real.sin m)]
  have hg1 : ∀ m : ℕ, 0 < m → (m : ℝ) < g m := by
    intro m hm
    have := abs_pos.mpr (L2 m hm)
    linarith [hge m]
  have hg2 : ∀ m : ℕ, g m ≤ m + 1 := by
    intro m
    linarith [hge m, Real.abs_sin_le_one (m : ℝ)]
  have cast_lt : ∀ a b : ℕ, a < b → (a : ℝ) + 1 ≤ b := by
    intro a b h
    exact_mod_cast Nat.lt_iff_add_one_le.mp h
  intro n hn
  have P1 : ∀ j : ℕ, 0 < j →
      (f j < g n ↔ j < n ∨ (j = n ∧ |Real.cos n| < |Real.sin n|)) := by
    intro j _
    rcases lt_trichotomy j n with h | h | h
    · have := cast_lt j n h
      exact ⟨fun _ => Or.inl h, fun _ => by linarith [hf2 j, hg1 n hn]⟩
    · subst h
      constructor
      · intro h'
        exact Or.inr ⟨rfl, by linarith [hfe j, hge j]⟩
      · rintro (h' | ⟨_, h'⟩)
        · exact absurd h' (lt_irrefl _)
        · linarith [hfe j, hge j]
    · have := cast_lt n j h
      constructor
      · intro h'
        linarith [hf1 j, hg2 n]
      · rintro (h' | ⟨h', _⟩) <;> omega
  have P2 : ∀ k : ℕ, 0 < k → (g k < g n ↔ k < n) := by
    intro k _
    rcases lt_trichotomy k n with h | h | h
    · have := cast_lt k n h
      exact ⟨fun _ => h, fun _ => by linarith [hg2 k, hg1 n hn]⟩
    · subst h
      exact ⟨fun h' => absurd h' (lt_irrefl _), fun h' => absurd h' (lt_irrefl _)⟩
    · have := cast_lt n k h
      constructor
      · intro h'
        linarith [hg0 k, hg2 n]
      · intro h'
        omega
  have P3 : ∀ j : ℕ, 0 < j → f j ≠ g n := by
    intro j _ h'
    rcases lt_trichotomy j n with h | h | h
    · have := cast_lt j n h
      linarith [hf2 j, hg1 n hn]
    · subst h
      apply L3 j
      linarith [hfe j, hge j]
    · have := cast_lt n j h
      linarith [hf1 j, hg2 n]
  refine ⟨P1, P2, P3, ?_⟩
  have e2 : (Finset.Icc 1 n).filter (fun k => g k < g n) = Finset.Ico 1 n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, (P2 k h1).mp h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.le⟩, (P2 k h1).mpr h2⟩
  by_cases hP : |Real.cos n| < |Real.sin n|
  · rw [if_pos hP]
    have e1 : (Finset.Icc 1 n).filter (fun j => f j < g n) = Finset.Icc 1 n := by
      apply Finset.filter_true_of_mem
      intro j hj
      rw [Finset.mem_Icc] at hj
      apply (P1 j hj.1).mpr
      rcases hj.2.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hP⟩
    rw [e1, e2, Nat.card_Icc, Nat.card_Ico]
    omega
  · rw [if_neg hP]
    have e1 : (Finset.Icc 1 n).filter (fun j => f j < g n) = Finset.Ico 1 n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        exact ⟨h1, ((P1 j h1).mp h3).resolve_right (fun h => hP h.2)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.le⟩, (P1 j h1).mpr (Or.inl h2)⟩
    rw [e1, e2, Nat.card_Ico]
    omega
