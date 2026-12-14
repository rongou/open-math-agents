import OMAReductions.R_oeis_a001101_R1_H4_R1

-- Step oeis-a001101.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a001101.R1.H4.R1
-- Credit: @sonyafarmer54-art
-- H1 := (∃ k N : ℕ, 1 ≤ k ∧ ∀ x : ℕ, N ≤ x → x ≤ k * Nat.count IsMoran x * (Nat.log 2 x) ^ 2) → (∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop, c ≤ (Nat.count IsMoran x : ℝ) * Real.log x ^ 2 / x)

theorem OMA.a001101_bridge (cnt : ℕ → ℕ)
    (h : ∃ k N : ℕ, 1 ≤ k ∧ ∀ x : ℕ, N ≤ x → x ≤ k * cnt x * (Nat.log 2 x) ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in Filter.atTop, c ≤ (cnt x : ℝ) * Real.log x ^ 2 / x := by
  obtain ⟨k, N, hk, hN⟩ := h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨Real.log 2 ^ 2 / k, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with x hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx1
  have h1 := hN x hxN
  have h1r : (x : ℝ) ≤ k * cnt x * (Nat.log 2 x : ℝ) ^ 2 := by exact_mod_cast h1
  have hpow : (2 : ℝ) ^ Nat.log 2 x ≤ x := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) := Nat.cast_nonneg _
  have hsq : ((Nat.log 2 x : ℝ) * Real.log 2) ^ 2 ≤ Real.log x ^ 2 :=
    pow_le_pow_left₀ (by positivity) hl 2
  have hc0 : (0 : ℝ) ≤ (cnt x : ℝ) := Nat.cast_nonneg _
  rw [div_le_div_iff₀ hkpos hxpos]
  calc Real.log 2 ^ 2 * x ≤ Real.log 2 ^ 2 * (k * cnt x * (Nat.log 2 x : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1r (by positivity)
    _ = k * cnt x * ((Nat.log 2 x : ℝ) * Real.log 2) ^ 2 := by ring
    _ ≤ k * cnt x * Real.log x ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = cnt x * Real.log x ^ 2 * k := by ring

theorem OMA.solution : OMA.R_oeis_a001101_R1_H4_R1.H1 := by
  intro h
  exact OMA.a001101_bridge _ h
