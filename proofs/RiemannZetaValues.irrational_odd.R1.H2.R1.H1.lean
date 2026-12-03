import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H2_R1

-- Proof of RiemannZetaValues.irrational_odd.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `RiemannZetaValues.irrational_odd.R1.H2.R1.H1`: equates `riemannZeta 5` to the real
Dirichlet series `∑' n, 1 / (n + 1)^5` and applies the Apéry-Dirichlet small linear-form
irrationality criterion.
-/

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1.H1 := by
  intro hcrit
  let α : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 5
  refine ⟨α, ?_, ?_⟩
  · rw [irrational_iff_ne_rational]
    intro a b hb hα
    have hb_pos : 0 < |(b : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hb)
    obtain ⟨p, q, hpos, hlt⟩ := hcrit b.natAbs
    have hbn : (b.natAbs : ℝ) = |(b : ℝ)| := by
      rcases le_total 0 b with hb0 | hb0
      · have h1 : ((b.natAbs : ℤ) : ℝ) = (b : ℝ) :=
          congrArg (Int.cast (R := ℝ)) (show (b.natAbs : ℤ) = b by omega)
        rw [Int.cast_natCast] at h1
        rw [h1, abs_of_nonneg (by exact_mod_cast hb0)]
      · have h1 : ((b.natAbs : ℤ) : ℝ) = ((-b : ℤ) : ℝ) :=
          congrArg (Int.cast (R := ℝ)) (show (b.natAbs : ℤ) = -b by omega)
        rw [Int.cast_natCast, Int.cast_neg] at h1
        rw [h1, abs_of_nonpos (by exact_mod_cast hb0)]
    have hdiff : (q : ℝ) * α - (p : ℝ) = ((q * a - p * b : ℤ) : ℝ) / (b : ℝ) := by
      have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
      rw [hα]
      push_cast
      rw [sub_div, mul_div_cancel_right₀ _ hb', mul_div_assoc]
    have habs_eq : |(q : ℝ) * α - (p : ℝ)| = |((q * a - p * b : ℤ) : ℝ)| / |(b : ℝ)| := by
      rw [hdiff, abs_div]
    have hk_ne : q * a - p * b ≠ 0 := by
      intro hk
      rw [habs_eq, hk, Int.cast_zero, abs_zero, zero_div] at hpos
      exact lt_irrefl 0 hpos
    have hk_ge : (1 : ℝ) ≤ |((q * a - p * b : ℤ) : ℝ)| := by
      rcases Int.lt_or_gt_of_ne hk_ne with hlt0 | hgt0
      · have hle : (q * a - p * b : ℤ) ≤ -1 := by omega
        have hle' : ((q * a - p * b : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hle
        rw [abs_of_neg (by linarith)]
        linarith
      · have hge : (1 : ℤ) ≤ q * a - p * b := by omega
        have hge' : (1 : ℝ) ≤ ((q * a - p * b : ℤ) : ℝ) := by exact_mod_cast hge
        rw [abs_of_pos (by linarith)]
        linarith
    have hlow : 1 / |(b : ℝ)| ≤ |(q : ℝ) * α - (p : ℝ)| := by
      rw [habs_eq]
      exact div_le_div_of_nonneg_right hk_ge hb_pos.le
    have hhigh : 1 / ((b.natAbs : ℝ) + 1) < 1 / |(b : ℝ)| := by
      rw [hbn]
      exact one_div_lt_one_div_of_lt hb_pos (by linarith)
    linarith
  · have hre : 1 < (5 : ℂ).re := by
      rw [show (5 : ℂ) = ((5 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
      norm_num
    have hz : riemannZeta (5 : ℂ) = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (5 : ℂ) :=
      zeta_eq_tsum_one_div_nat_add_one_cpow hre
    rw [hz]
    dsimp only [α]
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun n => ?_
    rw [show (5 : ℂ) = ((5 : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]
    push_cast
    rfl
