import OMAReductions.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1

/-! Choose a positive integer `m` with `ε m ≥ 1`. Raising both strict
inequalities to `m` and lowering the exponent of the radical sends the
real-exponent exceptional set into the integer-exponent exceptional set.

The earlier proof by @joaonevess uses the same exponent comparison.
https://github.com/lefttosolve2/open-math-agents/pull/135158 -/

namespace OMA.ABCRationalExponents

private theorem radical_one_le (n : ℕ) : 1 ≤ ABC.radical n := by
  unfold ABC.radical
  exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos)

private theorem integer_exponents {r s c m : ℕ} {ε : ℝ} (hr : 1 ≤ r) (hm : 0 < m)
    (he : 1 ≤ ε * (m : ℝ)) (h1 : (r : ℝ) ^ (1 + ε) < (c : ℝ))
    (h2 : (s : ℝ) ^ 2 * (r : ℝ) ^ ε < (c : ℝ)) :
    r ^ (m + 1) < c ^ m ∧ s ^ (2*m) * r < c ^ m := by
  have hR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hε : (↑(m + 1) : ℝ) ≤ (1 + ε) * (m : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith
  have hfirst : (r : ℝ) ^ (m+1) < (c : ℝ)^m := calc
    (r : ℝ) ^ (m+1) = (r : ℝ) ^ (↑(m + 1) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (r : ℝ) ^ ((1 + ε) * (m : ℝ)) := Real.rpow_le_rpow_of_exponent_le hR hε
    _ = ((r : ℝ) ^ (1 + ε)) ^ m := Real.rpow_mul_natCast hr0 _ _
    _ < (c : ℝ)^m := pow_lt_pow_left₀ h1 (Real.rpow_nonneg hr0 _) hm.ne'
  have hRpow : (r : ℝ) ≤ ((r : ℝ)^ε)^m := by
    have h := Real.rpow_le_rpow_of_exponent_le hR he
    rwa [Real.rpow_one, Real.rpow_mul_natCast hr0] at h
  have hsecond : (s : ℝ) ^ (2*m) * r < (c : ℝ)^m := calc
    (s : ℝ) ^ (2*m) * r = ((s : ℝ)^2)^m * r := by rw [pow_mul]
    _ ≤ ((s : ℝ)^2)^m * ((r : ℝ)^ε)^m := mul_le_mul_of_nonneg_left hRpow (by positivity)
    _ = ((s : ℝ)^2 * (r : ℝ)^ε)^m := (mul_pow _ _ _).symm
    _ < (c : ℝ)^m := pow_lt_pow_left₀ h2 (by positivity) hm.ne'
  exact ⟨by exact_mod_cast hfirst, by exact_mod_cast hsecond⟩

private theorem finite_of_integer : OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 : ℝ) (1 / ε))
  have hm1 : 1 ≤ m := by
    exact_mod_cast (le_max_left (1 : ℝ) (1 / ε)).trans hm.le
  have he : 1 ≤ ε * (m : ℝ) := by
    have hh := (div_lt_iff₀ hε).mp ((le_max_right (1 : ℝ) (1 / ε)).trans_lt hm)
    simpa only [mul_comm] using hh.le
  obtain ⟨K, hK⟩ := h m hm1
  refine ⟨K, hK.subset ?_⟩
  rintro ⟨a, b, c⟩ ⟨ha, hb, hc, hcop, hsum, hnotc, hnotab, hquality, hlarge, hsmall, hcube⟩
  have ⟨h1, h2⟩ := integer_exponents
    (radical_one_le (a*b*c)) (by omega : 0 < m) he hquality hsmall
  exact ⟨ha, hb, hc, hcop, hsum, hnotc, hnotab, h1, hlarge, h2, hcube⟩

end OMA.ABCRationalExponents

theorem OMA.solution : OMA.R_ABC_abc_variants_quality_R1_H2_R1_H1_R1.H1 :=
  OMA.ABCRationalExponents.finite_of_integer
