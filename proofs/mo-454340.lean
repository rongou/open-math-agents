import OMAStatements.S_mo_454340

open OMA.S_mo_454340 UpperHalfPlane

theorem OMA.solution : type_of% @OMA.S_mo_454340.main := by
  intro g ⟨M, hM⟩
  set M' : ℝ := max M 0
  have hM' : ∀ z : UpperHalfPlane, dist (g • z) z ≤ M' := fun z =>
    (hM z).trans (le_max_left M 0)
  set C : ℝ := (2 * Real.sinh (M' / 2)) ^ 2
  have hC_nonneg : 0 ≤ C := sq_nonneg _
  set a : ℝ := g.1 0 0
  set b : ℝ := g.1 0 1
  set c : ℝ := g.1 1 0
  set d : ℝ := g.1 1 1
  have hdet : a * d - b * c = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    exact h
  have hbound : ∀ (x y : ℝ), 0 < y →
      (c * (y ^ 2 - x ^ 2) + (a - d) * x + b) ^ 2 ≤ C * y ^ 2 := by
    intro x y hy
    let z : UpperHalfPlane := ⟨⟨x, y⟩, hy⟩
    have hsinh : dist ((g • z : UpperHalfPlane) : ℂ) (z : ℂ) /
        (2 * Real.sqrt ((g • z).im * z.im)) ≤ Real.sinh (M' / 2) :=
      (UpperHalfPlane.dist_le_iff_le_sinh).mp (hM' z)
    have hsqrt_pos : 0 < 2 * Real.sqrt ((g • z).im * z.im) := by
      have : 0 < (g • z).im * z.im := mul_pos (g • z).im_pos z.im_pos
      positivity
    have hdist_le : dist ((g • z : UpperHalfPlane) : ℂ) (z : ℂ) ≤
        2 * Real.sinh (M' / 2) * Real.sqrt ((g • z).im * z.im) := by
      have h1 := (div_le_iff₀ hsqrt_pos).mp hsinh
      linarith
    have hsq : Complex.normSq (((g • z : UpperHalfPlane) : ℂ) - (z : ℂ)) ≤
        C * ((g • z).im * z.im) := by
      have hnonneg : 0 ≤ dist ((g • z : UpperHalfPlane) : ℂ) (z : ℂ) := dist_nonneg
      have h2 : dist ((g • z : UpperHalfPlane) : ℂ) (z : ℂ) ^ 2 ≤
          (2 * Real.sinh (M' / 2) * Real.sqrt ((g • z).im * z.im)) ^ 2 :=
        pow_le_pow_left₀ hnonneg hdist_le 2
      rw [Complex.dist_eq, Complex.sq_norm] at h2
      have him_nonneg : 0 ≤ (g • z).im * z.im := le_of_lt (mul_pos (g • z).im_pos z.im_pos)
      rw [mul_pow, Real.sq_sqrt him_nonneg] at h2
      exact h2
    have hden_eq : denom (Matrix.SpecialLinearGroup.toGL g) z = (c : ℂ) * (z : ℂ) + (d : ℂ) := by
      simp [denom, c, d]
    have hden_ne : (c : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
      rw [← hden_eq]
      exact denom_ne_zero (Matrix.SpecialLinearGroup.toGL g) z
    have hden_pos : 0 < Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) :=
      Complex.normSq_pos.mpr hden_ne
    have hsub : ((g • z : UpperHalfPlane) : ℂ) - (z : ℂ) =
        ((a : ℂ) * (z : ℂ) + (b : ℂ) - (z : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ))) /
          ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      change ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) - (z : ℂ) = _
      rw [eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
    have him : (g • z).im = z.im / Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) := by
      have h1 := UpperHalfPlane.im_smul_eq_div_normSq (g := Matrix.SpecialLinearGroup.toGL g) (z := z)
      have hdet1 : |(Matrix.SpecialLinearGroup.toGL g).det.val| = 1 := by
        change |g.1.det| = 1
        rw [g.2, abs_one]
      rw [hdet1, one_mul, hden_eq] at h1
      exact h1
    rw [hsub, Complex.normSq_div, him] at hsq
    have hmul := mul_le_mul_of_nonneg_right hsq hden_pos.le
    rw [div_mul_cancel₀ _ hden_pos.ne'] at hmul
    have hrhs : C * (z.im / Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) * z.im) *
        Complex.normSq ((c : ℂ) * (z : ℂ) + (d : ℂ)) = C * y ^ 2 := by
      have hz_im : z.im = y := rfl
      rw [hz_im]
      field_simp [hden_pos.ne']
    rw [hrhs] at hmul
    have hre_le : (((a : ℂ) * (z : ℂ) + (b : ℂ) - (z : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ))).re) ^ 2 ≤
        Complex.normSq ((a : ℂ) * (z : ℂ) + (b : ℂ) - (z : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ))) := by
      rw [Complex.normSq_apply]
      nlinarith
    have hre_eq : ((a : ℂ) * (z : ℂ) + (b : ℂ) - (z : ℂ) * ((c : ℂ) * (z : ℂ) + (d : ℂ))).re =
        c * (y ^ 2 - x ^ 2) + (a - d) * x + b := by
      simp only [z, Complex.sub_re, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hre_eq] at hre_le
    exact hre_le.trans hmul
  have hc : c = 0 := by
    by_contra hc0
    have habs : 0 < |c| := abs_pos.mpr hc0
    have hb_nonneg : 0 ≤ |b| := abs_nonneg b
    set y : ℝ := (|b| + C + 2) / |c| + 1
    have hy : 0 < y := by positivity
    have hy1 : 1 ≤ y := by
      have : 0 ≤ (|b| + C + 2) / |c| := by positivity
      linarith
    have hcy : |b| + C + 2 ≤ |c| * y := by
      have h1 : |c| * ((|b| + C + 2) / |c|) = |b| + C + 2 := mul_div_cancel₀ _ habs.ne'
      nlinarith
    have h1 := hbound 0 y hy
    simp only [mul_zero, add_zero] at h1
    have h2 : (C + 2) * y ≤ |c * y ^ 2 + b| := by
      have htri : |c * y ^ 2| - |b| ≤ |c * y ^ 2 + b| := by
        have := abs_sub_abs_le_abs_sub (c * y ^ 2) (-b)
        simpa [sub_neg_eq_add] using this
      rw [abs_mul, abs_pow, abs_of_pos hy] at htri
      nlinarith
    have h3 : ((C + 2) * y) ^ 2 ≤ (c * y ^ 2 + b) ^ 2 := by
      rw [← sq_abs (c * y ^ 2 + b)]
      exact pow_le_pow_left₀ (by positivity) h2 2
    nlinarith
  have had : a = d := by
    by_contra had0
    have hne : a - d ≠ 0 := sub_ne_zero.mpr had0
    set x : ℝ := (|b| + C + 2) / (a - d)
    have h1 := hbound x 1 zero_lt_one
    rw [hc] at h1
    have hx : (a - d) * x = |b| + C + 2 := mul_div_cancel₀ _ hne
    have h2 : C + 2 ≤ (a - d) * x + b := by
      have := neg_abs_le b
      linarith
    nlinarith
  have hb : b = 0 := by
    by_contra hb0
    have habs : 0 < |b| := abs_pos.mpr hb0
    set y : ℝ := |b| / (C + 2)
    have hy : 0 < y := by positivity
    have h1 := hbound 0 y hy
    rw [hc, had] at h1
    simp only [zero_mul, sub_self, add_zero] at h1
    have hy_eq : (C + 2) * y = |b| := mul_div_cancel₀ _ (by positivity)
    have hsq_b : b ^ 2 = ((C + 2) * y) ^ 2 := by
      rw [hy_eq, sq_abs]
    nlinarith
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0, hc] at hdet
    norm_num at hdet
  intro z
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  change ((a : ℂ) * (z : ℂ) + (b : ℂ)) / ((c : ℂ) * (z : ℂ) + (d : ℂ)) = (z : ℂ)
  rw [hb, hc, ← had]
  simp only [Complex.ofReal_zero, add_zero, zero_mul, zero_add]
  exact mul_div_cancel_left₀ (z : ℂ) (Complex.ofReal_ne_zero.mpr ha_ne)
