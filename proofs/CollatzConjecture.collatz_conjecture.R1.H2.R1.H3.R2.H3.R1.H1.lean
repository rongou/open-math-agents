import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1

/-! # Mod-1024 affine descent for Collatz R1.H2.R1.H3.R2.H3.R1.H1 -/

-- Prior affine descent proof by @dmae97.
open CollatzConjecture

private abbrev L13 : List ℕ := [27, 31, 39, 47, 63, 71, 79, 91, 95, 103, 111, 123, 127]
private abbrev L64 : List ℕ := [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207,
  223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511,
  539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831,
  839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023]

private def drops (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ 1024 ∧ b < r)
  | k + 1, a, b =>
    if a ≤ 1024 ∧ b < r then true
    else if a % 2 ≠ 0 then false
    else if b % 2 = 0 then drops r k (a / 2) (b / 2)
    else drops r k (3 * a) (3 * b + 1)

private lemma sound (r q : ℕ) : ∀ k a b, drops r k a b = true →
    ∃ t, collatzStep^[t] (a * q + b) < 1024 * q + r := by
  have below (a b : ℕ) (ha : a ≤ 1024) (hb : b < r) :
      a * q + b < 1024 * q + r :=
    Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ ha) hb
  intro k
  induction k with
  | zero =>
    intro a b h
    obtain ⟨ha, hb⟩ : a ≤ 1024 ∧ b < r := of_decide_eq_true h
    exact ⟨0, below a b ha hb⟩
  | succ k ih =>
    intro a b h
    unfold drops at h
    split_ifs at h with hnow ha hb
    · exact ⟨0, below a b hnow.1 hnow.2⟩
    · have ea : a = 2 * (a / 2) := by omega
      have eb : b = 2 * (b / 2) := by omega
      have step : collatzStep (a * q + b) = a / 2 * q + b / 2 := by
        rw [show a * q + b = 2 * (a / 2 * q + b / 2) by
          nth_rw 1 [ea, eb]
          ring]
        simp [collatzStep]
      obtain ⟨t, ht⟩ := ih _ _ h
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply, step]⟩
    · have step : collatzStep (a * q + b) = (3 * a) * q + (3 * b + 1) := by
        have odd : ¬ Even (a * q + b) := by
          simp [Nat.even_iff, Nat.add_mod, Nat.mul_mod, not_ne_iff.mp ha, hb]
        simp only [collatzStep, if_neg odd]
        ring
      obtain ⟨t, ht⟩ := ih _ _ h
      exact ⟨t + 1, by rwa [Function.iterate_succ_apply, step]⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R2_H3_R1.H1 := by
  intro n _ h128 hnot
  have cert : ∀ r < 1024, r % 128 ∈ L13 → r ∉ L64 → drops r 16 1024 r = true := by
    decide +kernel
  have hr := cert _ (Nat.mod_lt n (by decide)) (by simpa [Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 1024)] using h128) hnot
  simpa only [Nat.div_add_mod] using sound (n % 1024) (n / 1024) 16 1024 _ hr
