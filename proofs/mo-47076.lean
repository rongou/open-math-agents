import OMAStatements.S_mo_47076

open Complex Matrix

namespace OMA.Disp

abbrev E := EuclideanSpace ℂ (Fin 3)

noncomputable def φ : Matrix (Fin 3) (Fin 3) ℂ ≃⋆ₐ[ℂ] (E →L[ℂ] E) := Matrix.toEuclideanCLM

noncomputable def ma : Matrix (Fin 3) (Fin 3) ℂ := !![0, 7/10, 0; 7/10, 0, 0; 0, 0, 0]
noncomputable def mb : Matrix (Fin 3) (Fin 3) ℂ := !![0, -(7/30)*I, 7/10; (7/30)*I, 0, 0; 7/10, 0, 0]

noncomputable def mexp (t : ℝ) (w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Real.cosh t : ℂ) • (ma*ma+mb*mb) + (Real.sinh t : ℂ) • (w • (ma*mb) + (star w) • (mb*ma))

lemma expr_eq (t : ℝ) (w : ℂ) : OMA.S_mo_47076.expression (φ ma) (φ mb) t w = φ (mexp t w) := by
  simp [OMA.S_mo_47076.expression, mexp, map_add, map_smul, map_mul]

lemma sa_a : IsSelfAdjoint (φ ma) := by
  apply IsSelfAdjoint.map
  ext i j; fin_cases i <;> fin_cases j <;> simp [ma, Matrix.star_apply]

lemma sa_b : IsSelfAdjoint (φ mb) := by
  apply IsSelfAdjoint.map
  ext i j; fin_cases i <;> fin_cases j <;> simp [mb, Matrix.star_apply]

noncomputable def mI : Matrix (Fin 3) (Fin 3) ℂ :=
  !![35525/36000, 0, 0; 0, 22736/36000, 9996/36000*I; 0, -(9996/36000)*I, 18081/36000]

lemma mexp_I : mexp (Real.log (5/4)) I = mI := by
  have hc : Real.cosh (Real.log (5/4)) = 41/40 := by
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hs : Real.sinh (Real.log (5/4)) = 9/40 := by
    rw [Real.sinh_eq, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  rw [mexp, hc, hs, mI]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ma, mb, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp [I_sq] <;> ring_nf


lemma app (M : Matrix (Fin 3) (Fin 3) ℂ) (x : E) (i : Fin 3) :
    (φ M x) i = (M *ᵥ (WithLp.ofLp x)) i := by
  rw [← Matrix.ofLp_toEuclideanCLM]; rfl

lemma poly (u v p q r s : ℝ) :
    (35525/36000)^2 * (u*u+v*v) +
      ((22736/36000*p - 9996/36000*s)^2 + (22736/36000*q + 9996/36000*r)^2 +
       ((9996/36000*q + 18081/36000*r)^2 + (-(9996/36000*p) + 18081/36000*s)^2))
      ≤ u*u+v*v+(p*p+q*q)+(r*r+s*s) := by
  ring_nf; linarith [sq_nonneg (p + s), sq_nonneg (q - r), sq_nonneg (p - s), sq_nonneg (q + r), mul_self_nonneg u, mul_self_nonneg v,
    sq_nonneg p, sq_nonneg q, sq_nonneg r, sq_nonneg s, sq_nonneg u, sq_nonneg v]

lemma nsq (z : ℂ) : ‖z‖^2 = z.re*z.re + z.im*z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

lemma upper : ‖φ (mexp (Real.log (5/4)) I)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [mexp_I, one_mul]
  have h1 := EuclideanSpace.norm_sq_eq x
  have h2 := EuclideanSpace.norm_sq_eq (φ mI x)
  have c0 : (φ mI x) 0 = 35525/36000 * x 0 := by
    rw [app]; simp [mI, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have c1 : (φ mI x) 1 = 22736/36000 * x 1 + 9996/36000*I * x 2 := by
    rw [app]; simp [mI, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have c2 : (φ mI x) 2 = -(9996/36000)*I * x 1 + 18081/36000 * x 2 := by
    rw [app]; simp [mI, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [Fin.sum_univ_three, c0, c1, c2] at h2
  rw [Fin.sum_univ_three] at h1
  rw [nsq, nsq, nsq] at h1 h2
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.ofReal_re, Complex.ofReal_im] at h2
  norm_num at h2
  have hx := norm_nonneg x
  have hy := norm_nonneg (φ mI x)
  have key : ‖φ mI x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h1, h2]
    have := poly (x 0).re (x 0).im (x 1).re (x 1).im (x 2).re (x 2).im
    nlinarith [this]
  nlinarith

lemma m00 (t : ℝ) (w : ℂ) (hw : w = 1 ∨ w = -1) : mexp t w 0 0 = (931/900 : ℂ) * (Real.cosh t : ℂ) := by
  rcases hw with rfl | rfl <;>
    simp [mexp, ma, mb, Matrix.mul_apply, Fin.sum_univ_three] <;> ring_nf <;> simp [I_sq] <;> ring_nf

lemma lower (t : ℝ) (w : ℂ) (hw : w = 1 ∨ w = -1) : 1 < ‖φ (mexp t w)‖ := by
  have h1 : (φ (mexp t w) (EuclideanSpace.single 0 1)) 0 = mexp t w 0 0 := by
    rw [app, EuclideanSpace.ofLp_single]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h2 := PiLp.norm_apply_le (φ (mexp t w) (EuclideanSpace.single 0 1)) 0
  have h3 := (φ (mexp t w)).le_opNorm (EuclideanSpace.single 0 1)
  rw [EuclideanSpace.norm_single, norm_one, mul_one] at h3
  rw [h1, m00 t w hw, norm_mul] at h2
  have hc := Real.one_le_cosh t
  have h4 : ‖((Real.cosh t : ℝ) : ℂ)‖ = Real.cosh t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t)]
  rw [h4] at h2
  have h5 : ‖(931/900 : ℂ)‖ = 931/900 := by
    rw [show (931/900 : ℂ) = ((931/900 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real]; norm_num
  rw [h5] at h2
  nlinarith

end OMA.Disp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_47076.main) := by
  intro h
  obtain ⟨t, w, hw, hn⟩ := h _ (OMA.Disp.φ OMA.Disp.ma) (OMA.Disp.φ OMA.Disp.mb)
    OMA.Disp.sa_a OMA.Disp.sa_b
    ⟨Real.log (5/4), Complex.I, by simp, by rw [OMA.Disp.expr_eq]; exact OMA.Disp.upper⟩
  rw [OMA.Disp.expr_eq] at hn
  exact absurd hn (not_le.mpr (OMA.Disp.lower t w hw))
