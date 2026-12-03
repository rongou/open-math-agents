import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `DensityHypothesis.density_hypothesis_zeta_zeros.R1.H1.R1.H1`

We prove both halves of the Hardy–Pólya Xi-function bridge:
1. **Evenness**: `1 / 2 + I * (-z) = 1 - (1 / 2 + I * z)`, so `completedRiemannZeta₀_one_sub` and
   `(-z) ^ 2 = z ^ 2` immediately give evenness of `(1/4 + z^2) * completedRiemannZeta₀(1/2 + I*z)`.
2. **Nontrivial zero transfer**: for any zero `s ≠ 1` of `riemannZeta` avoiding `-2 * (n + 1)`:
   - `s.re < 1` via `riemannZeta_ne_zero_of_one_le_re`, `s ≠ 0` via `riemannZeta_zero`, and
     `Gammaℝ s ≠ 0` via `Complex.Gammaℝ_eq_zero_iff`, giving `completedRiemannZeta s = 0`.
   - Functional symmetry `completedRiemannZeta_one_sub` yields `riemannZeta (1 - s) = 0`, whence
     `0 < s.re`.
   - Substituting `completedRiemannZeta_eq s` (`completedRiemannZeta₀ s - 1 / s - 1 / (1 - s) = 0`)
     and clearing denominators `s ≠ 0`, `1 - s ≠ 0` gives `s * (1 - s) * completedRiemannZeta₀ s = 1`,
     which matches `(1 / 4 + (-I * (s - 1 / 2)) ^ 2) * completedRiemannZeta₀ (1 / 2 + I * (-I * (s - 1 / 2))) = 1`.
-/

theorem OMA.solution : OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro z
    have harg : (1 / 2 : ℂ) + Complex.I * (-z) = 1 - (1 / 2 + Complex.I * z) := by ring
    rw [neg_sq, harg, completedRiemannZeta₀_one_sub]
  · intro s hs0 htriv hs1
    have hs_lt : s.re < 1 := by
      by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hs0
    have hs_ne0 : s ≠ 0 := by
      intro h0
      rw [h0, riemannZeta_zero] at hs0
      norm_num at hs0
    have hgamma_ne0 : Complex.Gammaℝ s ≠ 0 := by
      intro hg0
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg0
      cases n with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, neg_zero] at hn
        exact hs_ne0 hn
      | succ k =>
        apply htriv
        refine ⟨k, ?_⟩
        rw [hn]
        push_cast
        ring
    have hcomp : completedRiemannZeta s = 0 := by
      rw [riemannZeta_def_of_ne_zero hs_ne0] at hs0
      exact (div_eq_zero_iff.mp hs0).resolve_right hgamma_ne0
    have h1s_ne0 : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have h1s_zero : riemannZeta (1 - s) = 0 := by
      rw [riemannZeta_def_of_ne_zero h1s_ne0, completedRiemannZeta_one_sub, hcomp, zero_div]
    have hs_pos : 0 < s.re := by
      by_contra hle
      have h1s_ge : 1 ≤ (1 - s).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      exact riemannZeta_ne_zero_of_one_le_re h1s_ge h1s_zero
    have hrot : (1 / 2 : ℂ) + Complex.I * (-Complex.I * (s - 1 / 2)) = s := by
      have hi : Complex.I * (-Complex.I) = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      linear_combination (s - 1 / 2) * hi
    have hquad : (1 / 4 : ℂ) + (-Complex.I * (s - 1 / 2)) ^ 2 = s * (1 - s) := by
      have hi : (-Complex.I) ^ 2 = -1 := by
        rw [neg_sq, Complex.I_sq]
      linear_combination (s - 1 / 2) ^ 2 * hi
    rw [hrot, hquad]
    rw [completedRiemannZeta_eq s] at hcomp
    have hclear : s * (1 - s) * (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) = 0 := by
      rw [hcomp, mul_zero]
    have hexpand : s * (1 - s) * (completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)) =
        s * (1 - s) * completedRiemannZeta₀ s - 1 := by
      field_simp [hs_ne0, h1s_ne0]
      ring
    rw [hexpand] at hclear
    exact ⟨hs_pos, hs_lt, sub_eq_zero.mp hclear⟩
