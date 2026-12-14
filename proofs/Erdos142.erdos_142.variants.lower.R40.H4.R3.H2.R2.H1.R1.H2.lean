import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R40.H4.R3.H2.R2.H1.R1.H2: with n = D+2 and b = 1/n take m as the integer part of the n-th root of j; then exp(j^b) is below e^(m+1), m! is at most m^m, and (C e)^(m+1) is at most m^(2m) once m exceeds C e
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3_H2_R2_H1_R1.H2 := by
  intro C hC D
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = D + 2 := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by omega
  have hn2 : 2 ≤ n := by omega
  have hbpos : (0 : ℝ) < ((n : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.pos_of_ne_zero hn0)
  refine ⟨((n : ℕ) : ℝ)⁻¹, hbpos, ?_⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = C * Real.exp 1 := ⟨_, rfl⟩
  have he1 : 1 ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hW1 : 1 ≤ W := by
    rw [hW]
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr he1)]
  obtain ⟨m0, hm0⟩ : ∃ m0 : ℕ, m0 = ⌈W⌉₊ + 1 := ⟨_, rfl⟩
  rw [Filter.eventually_atTop]
  refine ⟨m0 ^ n + 2, ?_⟩
  intro j hj
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.findGreatest (fun i => i ^ n ≤ j) j := ⟨_, rfl⟩
  have hself : ∀ a : ℕ, a ≤ a ^ n := by
    intro a
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h]
      exact Nat.zero_le _
    · have h1 : a ^ 1 ≤ a ^ n := Nat.pow_le_pow_right h (by omega)
      rw [pow_one] at h1
      exact h1
  have hP0 : m0 ^ n ≤ j := by omega
  have hm0j : m0 ≤ j := le_trans (hself m0) hP0
  have hPm : m ^ n ≤ j := by
    rw [hm]
    exact Nat.findGreatest_spec (P := fun i => i ^ n ≤ j) hm0j hP0
  have hm0m : m0 ≤ m := by
    rw [hm]
    exact Nat.le_findGreatest (P := fun i => i ^ n ≤ j) hm0j hP0
  have hm1 : 1 ≤ m := by omega
  have hmj : m < j := by
    by_contra hcon
    push_neg at hcon
    have h1 : m ^ 2 ≤ m ^ n := Nat.pow_le_pow_right hm1 hn2
    rw [pow_two] at h1
    have h2 : 2 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    omega
  have hnot : j < (m + 1) ^ n := by
    by_contra hcon
    push_neg at hcon
    have h1 : m + 1 ≤ Nat.findGreatest (fun i => i ^ n ≤ j) j :=
      Nat.le_findGreatest (P := fun i => i ^ n ≤ j) hmj hcon
    rw [← hm] at h1
    omega
  refine ⟨m, ?_⟩
  have hmR1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hWm : W ≤ (m : ℝ) := by
    have h1 : ((⌈W⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [← hm0]
      exact_mod_cast hm0m
    have h2 := Nat.le_ceil W
    push_cast at h1
    linarith
  have hjb : (j : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) < (m : ℝ) + 1 := by
    have h1 : (j : ℝ) < ((m : ℝ) + 1) ^ n := by exact_mod_cast hnot
    have h2 : (j : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) < (((m : ℝ) + 1) ^ n) ^ (((n : ℕ) : ℝ)⁻¹) :=
      Real.rpow_lt_rpow (Nat.cast_nonneg j) h1 hbpos
    rw [Real.pow_rpow_inv_natCast (by linarith) hn0] at h2
    exact h2
  have hexp : Real.exp ((j : ℝ) ^ (((n : ℕ) : ℝ)⁻¹)) ≤ Real.exp 1 ^ (m + 1) := by
    have h1 : Real.exp (((m : ℝ) + 1) * 1) = Real.exp 1 ^ (m + 1) := by
      have h := Real.exp_nat_mul 1 (m + 1)
      push_cast at h
      exact h
    rw [← h1]
    apply Real.exp_le_exp.mpr
    linarith
  have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hF : (m.factorial : ℝ) ^ D ≤ ((m : ℝ) ^ m) ^ D := by
    first
      | exact pow_le_pow_left₀ (Nat.cast_nonneg _) hfac D
      | exact pow_le_pow_left (Nat.cast_nonneg _) hfac D
  have hCpos : 0 < C := by linarith
  have step1 : C ^ (m + 1) * (m.factorial : ℝ) ^ D * Real.exp ((j : ℝ) ^ (((n : ℕ) : ℝ)⁻¹))
      ≤ C ^ (m + 1) * ((m : ℝ) ^ m) ^ D * Real.exp 1 ^ (m + 1) := by
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left hF (pow_nonneg hCpos.le _)
    · exact hexp
    · exact (Real.exp_pos _).le
    · exact mul_nonneg (pow_nonneg hCpos.le _) (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)
  have step2 : C ^ (m + 1) * ((m : ℝ) ^ m) ^ D * Real.exp 1 ^ (m + 1)
      = W ^ (m + 1) * (m : ℝ) ^ (m * D) := by
    rw [hW, mul_pow, ← pow_mul]
    ring
  have step3 : W ^ (m + 1) ≤ (m : ℝ) ^ (2 * m) := by
    have h1 : W ^ (m + 1) ≤ W ^ (2 * m) := by
      first
        | exact pow_le_pow_right₀ hW1 (by omega)
        | exact pow_le_pow_right hW1 (by omega)
    have h2 : W ^ (2 * m) ≤ (m : ℝ) ^ (2 * m) := by
      first
        | exact pow_le_pow_left₀ (by linarith) hWm _
        | exact pow_le_pow_left (by linarith) hWm _
    exact le_trans h1 h2
  have step4 : (m : ℝ) ^ (2 * m) * (m : ℝ) ^ (m * D) = ((m : ℝ) ^ n) ^ m := by
    rw [← pow_add, ← pow_mul, hn]
    congr 1
    ring
  have step5 : ((m : ℝ) ^ n) ^ m ≤ (j : ℝ) ^ m := by
    have h1 : (m : ℝ) ^ n ≤ (j : ℝ) := by exact_mod_cast hPm
    first
      | exact pow_le_pow_left₀ (by positivity) h1 m
      | exact pow_le_pow_left (by positivity) h1 m
  calc C ^ (m + 1) * (m.factorial : ℝ) ^ D * Real.exp ((j : ℝ) ^ (((n : ℕ) : ℝ)⁻¹))
      ≤ C ^ (m + 1) * ((m : ℝ) ^ m) ^ D * Real.exp 1 ^ (m + 1) := step1
    _ = W ^ (m + 1) * (m : ℝ) ^ (m * D) := step2
    _ ≤ (m : ℝ) ^ (2 * m) * (m : ℝ) ^ (m * D) := mul_le_mul_of_nonneg_right step3 (by positivity)
    _ = ((m : ℝ) ^ n) ^ m := step4
    _ ≤ (j : ℝ) ^ m := step5
