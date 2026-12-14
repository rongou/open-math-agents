-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_Green36_green_36_variants_cks05_R1
/-! Pass from integer power bounds to real exponents by taking positive roots. -/

theorem OMA.solution : OMA.R_Green36_green_36_variants_cks05_R1.H1 := by
  intro h ε hε
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  let j := t + 1
  have hj : 0 < j := Nat.succ_pos t
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  have he : 1 / (j : ℝ) ≤ ε := by simpa [j] using ht.le
  apply ((h j hj).and_eventually (Filter.eventually_ge_atTop 1)).mono
  rintro n ⟨⟨H, inst, fin, A, B, h₁, h₂, h₃, hs⟩, hn⟩
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := lt_of_lt_of_le zero_lt_one hn₁
  have lower (a : ℕ) (ha : n ^ (2 * j) ≤ a ^ j * n) : (n : ℝ) ^ (2 - ε) ≤ a := by
    apply (Real.rpow_le_rpow_of_exponent_le hn₁ (sub_le_sub_left he 2)).trans
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hn₀.le _) (Nat.cast_nonneg a) hj.ne').mp
    apply (le_of_mul_le_mul_right · hn₀)
    calc
      ((n : ℝ) ^ (2 - 1 / (j : ℝ))) ^ j * n =
          (n : ℝ) ^ ((2 - 1 / (j : ℝ)) * j + 1) := by
            rw [Real.rpow_add hn₀, Real.rpow_mul_natCast hn₀.le, Real.rpow_one]
      _ = (n : ℝ) ^ (2 * j : ℕ) := by
        rw [← Real.rpow_natCast]
        congr 1
        push_cast
        field_simp
        ring
      _ ≤ (a : ℝ) ^ j * n := by exact_mod_cast ha
  refine ⟨H, inst, fin, A, B, lower _ h₁, ?_, fun i => ?_, hs⟩
  · apply LE.le.trans _ (Real.rpow_le_rpow_of_exponent_le hn₁ (add_le_add_right he 2))
    apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.rpow_nonneg hn₀.le _) hj.ne').mp
    rw [← Real.rpow_mul_natCast hn₀.le]
    have e : (2 + 1 / (j : ℝ)) * j = ((2 * j + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp
    rw [e, Real.rpow_natCast]
    exact_mod_cast h₂
  · simpa only [Nat.cast_mul] using lower _ (h₃ i)
