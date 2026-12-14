import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R30.H2.R3.H2.R2.H2.R1.H3: take the largest j with 2^(j^C) at most M; then log log M is at most C log(j+1), whose 17th power is o(j), so the exponential factor is below 2^(j-3)
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1.H3 := by
  have main : ∀ C J : ℕ, 1 ≤ C → ∀ᶠ M : ℕ in Filter.atTop, ∃ j ≥ J,
      (4 * (M : ℝ) + 1) * Real.exp ((Real.log (Real.log M)) ^ 17) ≤ M * (2 : ℝ) ^ j ∧
      2 ^ (j ^ C) ≤ M := by
    intro C J hC
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (C : ℝ) ^ 17 := ⟨_, rfl⟩
    have hA0 : 0 ≤ A := by
      rw [hA]
      positivity
    have hA1 : A + 1 ≠ 0 := by linarith
    obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.log 2 / (2 * (A + 1)) := ⟨_, rfl⟩
    have hc : 0 < c := by
      rw [hcdef]
      exact div_pos hlog2 (by linarith)
    have hcA : (A + 1) * c = Real.log 2 / 2 := by
      rw [hcdef]
      field_simp
    have hev := (Real.isLittleO_pow_log_id_atTop (n := 17)).def hc
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = max (max J (⌈a⌉₊ + 7)) 2 := ⟨_, rfl⟩
    have hKJ : J ≤ K := by
      rw [hK]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    have hKa : ⌈a⌉₊ + 7 ≤ K := by
      rw [hK]
      exact le_trans (le_max_right _ _) (le_max_left _ _)
    have hK2 : 2 ≤ K := by
      rw [hK]
      exact le_max_right _ _
    rw [Filter.eventually_atTop]
    refine ⟨2 ^ (K ^ C), ?_⟩
    intro M hM
    have hself : ∀ b : ℕ, b < 2 ^ (b ^ C) := by
      intro b
      rcases Nat.eq_zero_or_pos b with h | h
      · rw [h]
        exact pow_pos (by norm_num) _
      · have h1 : b ^ 1 ≤ b ^ C := Nat.pow_le_pow_right h hC
        rw [pow_one] at h1
        have h2 : b ^ C < 2 ^ (b ^ C) := by
          first
            | exact Nat.lt_two_pow_self
            | exact Nat.lt_two_pow_self _
        omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = Nat.findGreatest (fun i => 2 ^ (i ^ C) ≤ M) M := ⟨_, rfl⟩
    have hKM : K ≤ M := le_trans (le_of_lt (hself K)) hM
    have hPj : 2 ^ (j ^ C) ≤ M := by
      rw [hj]
      exact Nat.findGreatest_spec (P := fun i => 2 ^ (i ^ C) ≤ M) hKM hM
    have hKj : K ≤ j := by
      rw [hj]
      exact Nat.le_findGreatest (P := fun i => 2 ^ (i ^ C) ≤ M) hKM hM
    have hjM : j < M := lt_of_lt_of_le (hself j) hPj
    have hnot : M < 2 ^ ((j + 1) ^ C) := by
      by_contra hcon
      push_neg at hcon
      have h1 : j + 1 ≤ Nat.findGreatest (fun i => 2 ^ (i ^ C) ≤ M) M :=
        Nat.le_findGreatest (P := fun i => 2 ^ (i ^ C) ≤ M) hjM hcon
      rw [← hj] at h1
      omega
    obtain ⟨j', hj'⟩ : ∃ j' : ℕ, j = j' + 3 := ⟨j - 3, by omega⟩
    refine ⟨j, le_trans hKJ hKj, ?_, hPj⟩
    have hM3 : (3 : ℝ) ≤ (M : ℝ) := by
      have h : 3 ≤ M := by
        have h1 := hself K
        omega
      exact_mod_cast h
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    have hlogM1 : 1 ≤ Real.log (M : ℝ) := by
      rw [Real.le_log_iff_exp_le hMpos]
      have h := Real.exp_one_lt_d9
      linarith
    have hll0 : 0 ≤ Real.log (Real.log (M : ℝ)) := Real.log_nonneg hlogM1
    have hlt : (M : ℝ) < (2 : ℝ) ^ ((j + 1) ^ C) := by exact_mod_cast hnot
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((j + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have hxj : x = (j' : ℝ) + 4 := by
      rw [hx, hj']
      push_cast
      ring
    have hxpos : 0 < x := by
      rw [hxj]
      positivity
    have hlog1 : Real.log (M : ℝ) < x ^ C := by
      have h1 : Real.log (M : ℝ) < Real.log ((2 : ℝ) ^ ((j + 1) ^ C)) :=
        Real.log_lt_log hMpos hlt
      rw [Real.log_pow] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      have h3 : (0 : ℝ) ≤ (((j + 1) ^ C : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (((j + 1) ^ C : ℕ) : ℝ) * Real.log 2 ≤ (((j + 1) ^ C : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left h2 h3
      rw [hx]
      push_cast at h1 h4 ⊢
      linarith
    have hll : Real.log (Real.log (M : ℝ)) ≤ (C : ℝ) * Real.log x := by
      have h1 : Real.log (Real.log (M : ℝ)) < Real.log (x ^ C) :=
        Real.log_lt_log (by linarith) hlog1
      rw [Real.log_pow] at h1
      exact le_of_lt h1
    have hT1 : Real.log (Real.log (M : ℝ)) ^ 17 ≤ A * Real.log x ^ 17 := by
      have h1 : Real.log (Real.log (M : ℝ)) ^ 17 ≤ ((C : ℝ) * Real.log x) ^ 17 := by
        first
          | exact pow_le_pow_left₀ hll0 hll 17
          | exact pow_le_pow_left hll0 hll 17
      rw [mul_pow, ← hA] at h1
      exact h1
    have hxa : a ≤ x := by
      have h1 : ⌈a⌉₊ + 7 ≤ j := le_trans hKa hKj
      have h2 : ((⌈a⌉₊ + 7 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast h1
      have h3 := Nat.le_ceil a
      rw [hx]
      push_cast at h2 ⊢
      linarith
    have hx1 := ha x hxa
    have hx2 : Real.log x ^ 17 ≤ c * x := by
      have h1 := le_abs_self (Real.log x ^ 17)
      have h2 : |id x| = x := abs_of_pos hxpos
      rw [Real.norm_eq_abs, Real.norm_eq_abs, h2] at hx1
      linarith
    have hT2 : Real.log (Real.log (M : ℝ)) ^ 17 ≤ (j' : ℝ) * Real.log 2 := by
      have h1 : A * Real.log x ^ 17 ≤ A * (c * x) := mul_le_mul_of_nonneg_left hx2 hA0
      have h2 : A * (c * x) ≤ (A + 1) * (c * x) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_pos hc hxpos).le
      have h3 : (A + 1) * (c * x) = Real.log 2 / 2 * x := by
        rw [← mul_assoc, hcA]
      have h4 : (7 : ℝ) ≤ (j : ℝ) := by
        have h5 : 7 ≤ j := by omega
        exact_mod_cast h5
      have h6 : (j : ℝ) = (j' : ℝ) + 3 := by
        rw [hj']
        push_cast
        ring
      have h7 : Real.log 2 / 2 * x ≤ (j' : ℝ) * Real.log 2 := by
        rw [hxj]
        nlinarith [mul_nonneg hlog2.le (by linarith : (0 : ℝ) ≤ (j' : ℝ) - 4)]
      linarith
    have hE : Real.exp (Real.log (Real.log (M : ℝ)) ^ 17) ≤ (2 : ℝ) ^ j' := by
      have h1 : Real.exp ((j' : ℝ) * Real.log 2) = (2 : ℝ) ^ j' := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [← h1]
      exact Real.exp_le_exp.mpr hT2
    have h8 : 4 * (M : ℝ) + 1 ≤ 8 * (M : ℝ) := by linarith
    calc (4 * (M : ℝ) + 1) * Real.exp (Real.log (Real.log (M : ℝ)) ^ 17)
        ≤ 8 * (M : ℝ) * Real.exp (Real.log (Real.log (M : ℝ)) ^ 17) :=
          mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le
      _ ≤ 8 * (M : ℝ) * (2 : ℝ) ^ j' := mul_le_mul_of_nonneg_left hE (by linarith)
      _ = (M : ℝ) * (2 : ℝ) ^ j := by
          rw [hj', pow_add]
          ring
  intro C J
  rcases Nat.eq_zero_or_pos C with hC | hC
  · rw [hC]
    refine (main 1 (max J 1) le_rfl).mono ?_
    rintro M ⟨j, hj, h1, h2⟩
    refine ⟨j, le_trans (le_max_left _ _) hj, h1, ?_⟩
    have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
    have h3 : 2 ^ (j ^ 0) ≤ 2 ^ (j ^ 1) :=
      Nat.pow_le_pow_right (by norm_num) (by rw [pow_zero, pow_one]; exact hj1)
    exact le_trans h3 h2
  · exact main C J hC
