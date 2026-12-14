import OMAStatements.S_mo_112045

private lemma hasDerivAt_ampPhase_1d (p q p' q' : ℝ → ℝ)
    (hp : ∀ t, HasDerivAt p (p' t) t) (hq : ∀ t, HasDerivAt q (q' t) t) (t : ℝ) :
    HasDerivAt (fun u => (p u : ℂ) * Complex.exp (Complex.I * (q u : ℂ)))
      (((p' t : ℂ) + Complex.I * (p t : ℂ) * (q' t : ℂ)) *
        Complex.exp (Complex.I * (q t : ℂ))) t := by
  have hpC : HasDerivAt (fun u => (p u : ℂ)) (p' t : ℂ) t := (hp t).ofReal_comp
  have hqC : HasDerivAt (fun u => (q u : ℂ)) (q' t : ℂ) t := (hq t).ofReal_comp
  have hiq : HasDerivAt (fun u => Complex.I * (q u : ℂ)) (Complex.I * (q' t : ℂ)) t :=
    hqC.const_mul Complex.I
  have hexp : HasDerivAt (fun u => Complex.exp (Complex.I * (q u : ℂ)))
      (Complex.exp (Complex.I * (q t : ℂ)) * (Complex.I * (q' t : ℂ))) t :=
    hiq.cexp
  refine (hpC.mul hexp).congr_deriv ?_
  ring

private lemma hasDerivAt_ampPhase_1d_second (p q p' q' : ℝ → ℝ) (p'' q'' t : ℝ)
    (hp : ∀ u, HasDerivAt p (p' u) u) (hp' : HasDerivAt p' p'' t)
    (hq : ∀ u, HasDerivAt q (q' u) u) (hq' : HasDerivAt q' q'' t) :
    HasDerivAt
      (fun u => ((p' u : ℂ) + Complex.I * (p u : ℂ) * (q' u : ℂ)) *
        Complex.exp (Complex.I * (q u : ℂ)))
      ((((p'' - p t * (q' t) ^ 2 : ℝ) : ℂ) +
        Complex.I * ((p t * q'' + 2 * p' t * q' t : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (q t : ℂ))) t := by
  have hpC : HasDerivAt (fun u => (p u : ℂ)) (p' t : ℂ) t := (hp t).ofReal_comp
  have hp'C : HasDerivAt (fun u => (p' u : ℂ)) (p'' : ℂ) t := hp'.ofReal_comp
  have hqC : HasDerivAt (fun u => (q u : ℂ)) (q' t : ℂ) t := (hq t).ofReal_comp
  have hq'C : HasDerivAt (fun u => (q' u : ℂ)) (q'' : ℂ) t := hq'.ofReal_comp
  have h1 : HasDerivAt (fun u => Complex.I * (p u : ℂ) * (q' u : ℂ))
      (Complex.I * (p' t : ℂ) * (q' t : ℂ) + Complex.I * (p t : ℂ) * (q'' : ℂ)) t :=
    (hpC.const_mul Complex.I).mul hq'C
  have h2 : HasDerivAt (fun u => (p' u : ℂ) + Complex.I * (p u : ℂ) * (q' u : ℂ))
      ((p'' : ℂ) + (Complex.I * (p' t : ℂ) * (q' t : ℂ) + Complex.I * (p t : ℂ) * (q'' : ℂ))) t :=
    hp'C.add h1
  have hexp : HasDerivAt (fun u => Complex.exp (Complex.I * (q u : ℂ)))
      (Complex.exp (Complex.I * (q t : ℂ)) * (Complex.I * (q' t : ℂ))) t :=
    (hqC.const_mul Complex.I).cexp
  refine (h2.mul hexp).congr_deriv ?_
  push_cast
  ring_nf
  simp [Complex.I_sq]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_112045.main := by
  intro A g a x y Ax Ay gx gy Axx Ayy gxx gyy hAx hAxx hAy hAyy hgx hgxx hgy hgyy
  refine ⟨fun u => ((Ax u : ℂ) + Complex.I * (A u y : ℂ) * (gx u : ℂ)) *
            Complex.exp (Complex.I * (g u y : ℂ)),
          fun v => ((Ay v : ℂ) + Complex.I * (A x v : ℂ) * (gy v : ℂ)) *
            Complex.exp (Complex.I * (g x v : ℂ)),
          (((Axx - A x y * (gx x) ^ 2 : ℝ) : ℂ) +
            Complex.I * ((A x y * gxx + 2 * Ax x * gx x : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (g x y : ℂ)),
          (((Ayy - A x y * (gy y) ^ 2 : ℝ) : ℂ) +
            Complex.I * ((A x y * gyy + 2 * Ay y * gy y : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (g x y : ℂ)),
          ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    exact hasDerivAt_ampPhase_1d (fun t => A t y) (fun t => g t y) Ax gx hAx hgx u
  · exact hasDerivAt_ampPhase_1d_second (fun t => A t y) (fun t => g t y) Ax gx Axx gxx x
      hAx hAxx hgx hgxx
  · intro v
    exact hasDerivAt_ampPhase_1d (fun t => A x t) (fun t => g x t) Ay gy hAy hgy v
  · exact hasDerivAt_ampPhase_1d_second (fun t => A x t) (fun t => g x t) Ay gy Ayy gyy y
      hAy hAyy hgy hgyy
  · have hsum :
        (((Axx - A x y * (gx x) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((A x y * gxx + 2 * Ax x * gx x : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (g x y : ℂ)) +
        (((Ayy - A x y * (gy y) ^ 2 : ℝ) : ℂ) +
          Complex.I * ((A x y * gyy + 2 * Ay y * gy y : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (g x y : ℂ)) +
        (a : ℂ) * OMA.S_mo_112045.ampPhase A g x y =
        (((Axx + Ayy + (a - (gx x) ^ 2 - (gy y) ^ 2) * A x y : ℝ) : ℂ) +
          Complex.I * ((A x y * (gxx + gyy) + 2 * (Ax x * gx x + Ay y * gy y) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (g x y : ℂ)) := by
      simp only [OMA.S_mo_112045.ampPhase]
      push_cast
      ring
    rw [hsum, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _)]
    constructor
    · intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, add_zero, zero_add, Complex.add_im,
        Complex.mul_im, one_mul, Complex.zero_im] at hre him
      exact ⟨hre, him⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2]
      simp
