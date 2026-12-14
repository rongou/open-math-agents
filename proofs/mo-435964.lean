import OMAStatements.S_mo_435964

section

open OMA.S_mo_435964

private noncomputable def gauss1 (t z : ℝ) : ℂ :=
  Complex.exp (-(((z ^ 2 / (4 * t) : ℝ) : ℂ)))

private lemma hasDerivAt_ofReal_sq_div (t z : ℝ) (ht : 0 < t) :
    HasDerivAt (fun w : ℝ => (-(((w ^ 2 / (4 * t) : ℝ) : ℂ))))
      (-(z : ℂ) / (2 * (t : ℂ))) z := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have h1 : HasDerivAt (fun w : ℝ => w ^ 2 / (4 * t)) (z / (2 * t)) z := by
    have hsq : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by
      simpa using hasDerivAt_pow 2 z
    exact (hsq.div_const (4 * t)).congr_deriv (by field_simp [ht0]; ring)
  exact (h1.ofReal_comp.neg).congr_deriv (by push_cast; ring)

private lemma hasDerivAt_gauss1 (t z : ℝ) (ht : 0 < t) :
    HasDerivAt (gauss1 t) ((-(z : ℂ) / (2 * (t : ℂ))) * gauss1 t z) z := by
  exact ((hasDerivAt_ofReal_sq_div t z ht).cexp).congr_deriv (by unfold gauss1; ring)

private lemma deriv_gauss1 (t z : ℝ) (ht : 0 < t) :
    deriv (gauss1 t) z = (-(z : ℂ) / (2 * (t : ℂ))) * gauss1 t z :=
  (hasDerivAt_gauss1 t z ht).deriv

private lemma hasDerivAt_deriv_gauss1 (t z : ℝ) (ht : 0 < t) :
    HasDerivAt (fun w : ℝ => (-(w : ℂ) / (2 * (t : ℂ))) * gauss1 t w)
      ((-(1 : ℂ) / (2 * (t : ℂ)) + (z : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) * gauss1 t z) z := by
  have hlin : HasDerivAt (fun w : ℝ => -(w : ℂ) / (2 * (t : ℂ)))
      (-(1 : ℂ) / (2 * (t : ℂ))) z := by
    have h1 : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.neg).div_const (2 * (t : ℂ))
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  exact (hlin.mul (hasDerivAt_gauss1 t z ht)).congr_deriv (by field_simp [ht0]; ring)

private lemma deriv2_gauss1 (t z : ℝ) (ht : 0 < t) :
    deriv (fun y : ℝ => deriv (gauss1 t) y) z =
      (-(1 : ℂ) / (2 * (t : ℂ)) + (z : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) * gauss1 t z := by
  have heq : (fun y : ℝ => deriv (gauss1 t) y) =
      (fun y : ℝ => (-(y : ℂ) / (2 * (t : ℂ))) * gauss1 t y) := by
    funext y
    exact deriv_gauss1 t y ht
  rw [heq]
  exact (hasDerivAt_deriv_gauss1 t z ht).deriv

private lemma heatSol_factor_x1 (ξ : ℂ) (t x₁ x₂ x₃ x₄ : ℝ) :
    heatSol ξ t x₁ x₂ x₃ x₄ =
      (Complex.exp (ξ * (x₄ : ℂ)) *
        Complex.exp (-(((x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) / (4 * t) : ℝ) : ℂ)) /
        ((4 * t ^ 2 : ℝ) : ℂ)) * gauss1 t x₁ := by
  unfold heatSol gauss1
  rw [div_mul_eq_mul_div, mul_assoc]
  congr 2
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma heatSol_factor_x2 (ξ : ℂ) (t x₁ x₂ x₃ x₄ : ℝ) :
    heatSol ξ t x₁ x₂ x₃ x₄ =
      (Complex.exp (ξ * (x₄ : ℂ)) *
        Complex.exp (-(((x₁ ^ 2 + x₃ ^ 2 + x₄ ^ 2) / (4 * t) : ℝ) : ℂ)) /
        ((4 * t ^ 2 : ℝ) : ℂ)) * gauss1 t x₂ := by
  unfold heatSol gauss1
  rw [div_mul_eq_mul_div, mul_assoc]
  congr 2
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma heatSol_factor_x3 (ξ : ℂ) (t x₁ x₂ x₃ x₄ : ℝ) :
    heatSol ξ t x₁ x₂ x₃ x₄ =
      (Complex.exp (ξ * (x₄ : ℂ)) *
        Complex.exp (-(((x₁ ^ 2 + x₂ ^ 2 + x₄ ^ 2) / (4 * t) : ℝ) : ℂ)) /
        ((4 * t ^ 2 : ℝ) : ℂ)) * gauss1 t x₃ := by
  unfold heatSol gauss1
  rw [div_mul_eq_mul_div, mul_assoc]
  congr 2
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma heatSol_factor_x4 (ξ : ℂ) (t x₁ x₂ x₃ x₄ : ℝ) :
    heatSol ξ t x₁ x₂ x₃ x₄ =
      (Complex.exp (-(((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / (4 * t) : ℝ) : ℂ)) /
        ((4 * t ^ 2 : ℝ) : ℂ)) * (Complex.exp (ξ * (x₄ : ℂ)) * gauss1 t x₄) := by
  unfold heatSol gauss1
  rw [div_mul_eq_mul_div]
  congr 1
  rw [mul_left_comm]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma deriv2_const_mul (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    deriv (fun y : ℝ => deriv (fun z : ℝ => c * f z) y) x =
      c * deriv (fun y : ℝ => deriv f y) x := by
  have h1 : (fun y : ℝ => deriv (fun z : ℝ => c * f z) y) = (fun y : ℝ => c * deriv f y) := by
    funext y
    exact deriv_const_mul_field c
  rw [h1]
  exact deriv_const_mul_field c

private lemma hasDerivAt_exp_mul_gauss1 (ξ : ℂ) (t z : ℝ) (ht : 0 < t) :
    HasDerivAt (fun w : ℝ => Complex.exp (ξ * (w : ℂ)) * gauss1 t w)
      ((ξ - (z : ℂ) / (2 * (t : ℂ))) * (Complex.exp (ξ * (z : ℂ)) * gauss1 t z)) z := by
  have h1 : HasDerivAt (fun w : ℝ => ξ * (w : ℂ)) ξ z := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := z)).const_mul ξ
  have hexp : HasDerivAt (fun w : ℝ => Complex.exp (ξ * (w : ℂ)))
      (Complex.exp (ξ * (z : ℂ)) * ξ) z := h1.cexp
  exact (hexp.mul (hasDerivAt_gauss1 t z ht)).congr_deriv (by ring)

private lemma deriv_exp_mul_gauss1 (ξ : ℂ) (t z : ℝ) (ht : 0 < t) :
    deriv (fun w : ℝ => Complex.exp (ξ * (w : ℂ)) * gauss1 t w) z =
      (ξ - (z : ℂ) / (2 * (t : ℂ))) * (Complex.exp (ξ * (z : ℂ)) * gauss1 t z) :=
  (hasDerivAt_exp_mul_gauss1 ξ t z ht).deriv

private lemma deriv2_exp_mul_gauss1 (ξ : ℂ) (t z : ℝ) (ht : 0 < t) :
    deriv (fun y : ℝ => deriv (fun w : ℝ => Complex.exp (ξ * (w : ℂ)) * gauss1 t w) y) z =
      ((ξ - (z : ℂ) / (2 * (t : ℂ))) ^ 2 - (1 : ℂ) / (2 * (t : ℂ))) *
        (Complex.exp (ξ * (z : ℂ)) * gauss1 t z) := by
  have heq : (fun y : ℝ => deriv (fun w : ℝ => Complex.exp (ξ * (w : ℂ)) * gauss1 t w) y) =
      (fun y : ℝ => (ξ - (y : ℂ) / (2 * (t : ℂ))) * (Complex.exp (ξ * (y : ℂ)) * gauss1 t y)) := by
    funext y
    exact deriv_exp_mul_gauss1 ξ t y ht
  rw [heq]
  have hlin : HasDerivAt (fun y : ℝ => ξ - (y : ℂ) / (2 * (t : ℂ)))
      (-(1 : ℂ) / (2 * (t : ℂ))) z := by
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
    exact ((h1.div_const (2 * (t : ℂ))).const_sub ξ).congr_deriv (by ring)
  exact ((hlin.mul (hasDerivAt_exp_mul_gauss1 ξ t z ht)).congr_deriv (by ring)).deriv

private lemma hasDerivAt_heatSol_t (ξ : ℂ) (t x₁ x₂ x₃ x₄ : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => heatSol ξ s x₁ x₂ x₃ x₄)
      ((-(2 : ℂ) / (t : ℂ) +
        ((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 : ℝ) : ℂ) / (4 * (t : ℂ) ^ 2)) *
        heatSol ξ t x₁ x₂ x₃ x₄) t := by
  set r2 : ℝ := x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2
  have ht0 : t ≠ 0 := ne_of_gt ht
  have ht0c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
  have hinv : HasDerivAt (fun s : ℝ => r2 / (4 * s)) (-(r2 / (4 * t ^ 2))) t := by
    have h1 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
      simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => (4 * s)⁻¹) (-4 / (4 * t) ^ 2) t :=
      h1.inv (by positivity)
    have h3 : HasDerivAt (fun s : ℝ => r2 * (4 * s)⁻¹) (r2 * (-4 / (4 * t) ^ 2)) t :=
      h2.const_mul r2
    have hfun : (fun s : ℝ => r2 / (4 * s)) = (fun s : ℝ => r2 * (4 * s)⁻¹) := by
      funext s; rw [div_eq_mul_inv]
    rw [hfun]
    exact h3.congr_deriv (by field_simp [ht0])
  have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-(((r2 / (4 * s) : ℝ) : ℂ))))
      (Complex.exp (-(((r2 / (4 * t) : ℝ) : ℂ))) * ((r2 / (4 * t ^ 2) : ℝ) : ℂ)) t := by
    exact ((hinv.ofReal_comp.neg).cexp).congr_deriv (by dsimp only [Pi.neg_apply]; push_cast; ring)
  have hden : HasDerivAt (fun s : ℝ => ((4 * s ^ 2 : ℝ) : ℂ)) ((8 * t : ℝ) : ℂ) t := by
    have h1 : HasDerivAt (fun s : ℝ => 4 * s ^ 2) (8 * t) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact (hsq.const_mul (4 : ℝ)).congr_deriv (by ring)
    exact h1.ofReal_comp
  have hdiv := hexp.div hden (Complex.ofReal_ne_zero.mpr (by positivity))
  have hmul := hdiv.const_mul (Complex.exp (ξ * (x₄ : ℂ)))
  have hfun : (fun s : ℝ => heatSol ξ s x₁ x₂ x₃ x₄) =
      (fun s : ℝ => Complex.exp (ξ * (x₄ : ℂ)) *
        (Complex.exp (-(((r2 / (4 * s) : ℝ) : ℂ))) / ((4 * s ^ 2 : ℝ) : ℂ))) := by
    funext s
    unfold heatSol
    rw [mul_div_assoc]
  rw [hfun]
  exact hmul.congr_deriv (by unfold heatSol; dsimp only [r2]; push_cast; field_simp [ht0c]; ring)

private lemma tendsto_heatSol_cocompact (ξ : ℂ) (t x₁ x₂ x₃ : ℝ) (ht : 0 < t) :
    Filter.Tendsto (fun x₄ : ℝ => heatSol ξ t x₁ x₂ x₃ x₄)
      (Filter.cocompact ℝ) (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_iff, Filter.mem_cocompact]
  set M : ℝ := max 1 (max (4 * t * (|ξ.re| + 1)) (|Real.log (ε * (4 * t ^ 2))| + 1))
  refine ⟨Set.Icc (-M) M, isCompact_Icc, ?_⟩
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
  have hM1 : 1 ≤ M := le_max_left _ _
  have hax : M < |x| := by
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hM2 : 4 * t * (|ξ.re| + 1) ≤ M :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hM3 : |Real.log (ε * (4 * t ^ 2))| + 1 ≤ M :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hnorm : dist (heatSol ξ t x₁ x₂ x₃ x) 0 =
      Real.exp (ξ.re * x - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x ^ 2) / (4 * t)) / (4 * t ^ 2) := by
    rw [dist_zero_right]
    unfold heatSol
    rw [norm_div, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ 4 * t ^ 2), ← Real.exp_add]
    congr 2
    have h1 : (ξ * (x : ℂ)).re = ξ.re * x := by simp [Complex.mul_re]
    have h2 : (-(((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x ^ 2) / (4 * t) : ℝ) : ℂ)).re =
        -((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x ^ 2) / (4 * t)) := by
      rw [Complex.neg_re, Complex.ofReal_re]
    rw [h1, h2]
    ring
  change dist (heatSol ξ t x₁ x₂ x₃ x) 0 < ε
  rw [hnorm]
  have hpos : 0 < 4 * t := by positivity
  have hpos2 : 0 < 4 * t ^ 2 := by positivity
  have hre : ξ.re * x ≤ |ξ.re| * |x| := by
    calc ξ.re * x ≤ |ξ.re * x| := le_abs_self _
      _ = |ξ.re| * |x| := abs_mul _ _
  have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
  have hquad : ξ.re * x - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x ^ 2) / (4 * t) <
      Real.log (ε * (4 * t ^ 2)) := by
    have hnn : 0 ≤ (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / (4 * t) := by positivity
    have h1 : (|ξ.re| + 1) * |x| ≤ x ^ 2 / (4 * t) := by
      rw [← hsq, le_div_iff₀ hpos]
      nlinarith
    have h2 : |Real.log (ε * (4 * t ^ 2))| < |x| := by linarith
    have hlog : -|Real.log (ε * (4 * t ^ 2))| ≤ Real.log (ε * (4 * t ^ 2)) := neg_abs_le _
    have hsplit : (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x ^ 2) / (4 * t) =
        (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / (4 * t) + x ^ 2 / (4 * t) := by ring
    linarith
  have hexp : Real.exp (ξ.re * x - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x ^ 2) / (4 * t)) <
      ε * (4 * t ^ 2) := by
    calc Real.exp (ξ.re * x - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x ^ 2) / (4 * t))
        < Real.exp (Real.log (ε * (4 * t ^ 2))) := Real.exp_lt_exp.mpr hquad
      _ = ε * (4 * t ^ 2) := Real.exp_log (by positivity)
  rwa [div_lt_iff₀ hpos2]

theorem OMA.solution : type_of% @OMA.S_mo_435964.main := by
  constructor
  · intro ξ t x₁ x₂ x₃ x₄ ht
    have ht_deriv := (hasDerivAt_heatSol_t ξ t x₁ x₂ x₃ x₄ ht).deriv
    have hx1 : deriv (fun y : ℝ => deriv (fun z : ℝ => heatSol ξ t z x₂ x₃ x₄) y) x₁ =
        (-(1 : ℂ) / (2 * (t : ℂ)) + (x₁ : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) *
          heatSol ξ t x₁ x₂ x₃ x₄ := by
      have hfun : (fun z : ℝ => heatSol ξ t z x₂ x₃ x₄) =
          (fun z : ℝ => (Complex.exp (ξ * (x₄ : ℂ)) *
            Complex.exp (-(((x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2) / (4 * t) : ℝ) : ℂ)) /
            ((4 * t ^ 2 : ℝ) : ℂ)) * gauss1 t z) := by
        funext z; exact heatSol_factor_x1 ξ t z x₂ x₃ x₄
      rw [hfun, deriv2_const_mul, deriv2_gauss1 t x₁ ht, heatSol_factor_x1]
      ring
    have hx2 : deriv (fun y : ℝ => deriv (fun z : ℝ => heatSol ξ t x₁ z x₃ x₄) y) x₂ =
        (-(1 : ℂ) / (2 * (t : ℂ)) + (x₂ : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) *
          heatSol ξ t x₁ x₂ x₃ x₄ := by
      have hfun : (fun z : ℝ => heatSol ξ t x₁ z x₃ x₄) =
          (fun z : ℝ => (Complex.exp (ξ * (x₄ : ℂ)) *
            Complex.exp (-(((x₁ ^ 2 + x₃ ^ 2 + x₄ ^ 2) / (4 * t) : ℝ) : ℂ)) /
            ((4 * t ^ 2 : ℝ) : ℂ)) * gauss1 t z) := by
        funext z; exact heatSol_factor_x2 ξ t x₁ z x₃ x₄
      rw [hfun, deriv2_const_mul, deriv2_gauss1 t x₂ ht, heatSol_factor_x2]
      ring
    have hx3 : deriv (fun y : ℝ => deriv (fun z : ℝ => heatSol ξ t x₁ x₂ z x₄) y) x₃ =
        (-(1 : ℂ) / (2 * (t : ℂ)) + (x₃ : ℂ) ^ 2 / (4 * (t : ℂ) ^ 2)) *
          heatSol ξ t x₁ x₂ x₃ x₄ := by
      have hfun : (fun z : ℝ => heatSol ξ t x₁ x₂ z x₄) =
          (fun z : ℝ => (Complex.exp (ξ * (x₄ : ℂ)) *
            Complex.exp (-(((x₁ ^ 2 + x₂ ^ 2 + x₄ ^ 2) / (4 * t) : ℝ) : ℂ)) /
            ((4 * t ^ 2 : ℝ) : ℂ)) * gauss1 t z) := by
        funext z; exact heatSol_factor_x3 ξ t x₁ x₂ z x₄
      rw [hfun, deriv2_const_mul, deriv2_gauss1 t x₃ ht, heatSol_factor_x3]
      ring
    have hx4_1 : deriv (fun z : ℝ => heatSol ξ t x₁ x₂ x₃ z) x₄ =
        (ξ - (x₄ : ℂ) / (2 * (t : ℂ))) * heatSol ξ t x₁ x₂ x₃ x₄ := by
      have hfun : (fun z : ℝ => heatSol ξ t x₁ x₂ x₃ z) =
          (fun z : ℝ => (Complex.exp (-(((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / (4 * t) : ℝ) : ℂ)) /
            ((4 * t ^ 2 : ℝ) : ℂ)) * (Complex.exp (ξ * (z : ℂ)) * gauss1 t z)) := by
        funext z; exact heatSol_factor_x4 ξ t x₁ x₂ x₃ z
      rw [hfun, deriv_const_mul_field, deriv_exp_mul_gauss1 ξ t x₄ ht, heatSol_factor_x4]
      ring
    have hx4_2 : deriv (fun y : ℝ => deriv (fun z : ℝ => heatSol ξ t x₁ x₂ x₃ z) y) x₄ =
        ((ξ - (x₄ : ℂ) / (2 * (t : ℂ))) ^ 2 - (1 : ℂ) / (2 * (t : ℂ))) *
          heatSol ξ t x₁ x₂ x₃ x₄ := by
      have hfun : (fun z : ℝ => heatSol ξ t x₁ x₂ x₃ z) =
          (fun z : ℝ => (Complex.exp (-(((x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) / (4 * t) : ℝ) : ℂ)) /
            ((4 * t ^ 2 : ℝ) : ℂ)) * (Complex.exp (ξ * (z : ℂ)) * gauss1 t z)) := by
        funext z; exact heatSol_factor_x4 ξ t x₁ x₂ x₃ z
      rw [hfun, deriv2_const_mul, deriv2_exp_mul_gauss1 ξ t x₄ ht, heatSol_factor_x4]
      ring
    rw [ht_deriv, hx1, hx2, hx3, hx4_1, hx4_2]
    have ht0c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
    push_cast
    field_simp [ht0c]
    ring
  · intro ξ t x₁ x₂ x₃ ht
    exact tendsto_heatSol_cocompact ξ t x₁ x₂ x₃ ht

end
