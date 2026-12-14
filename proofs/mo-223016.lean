import OMAStatements.S_mo_223016

open OMA.S_mo_223016

namespace OMA.P_mo_223016

noncomputable def F (p : V) : ℝ := Real.exp ((p.2.1 * Real.cos p.1 + p.2.2 * Real.sin p.1) ^ 2)

lemma d1 (m s : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (m * s ^ 2))
    (Real.exp (m * s ^ 2) * (m * (2 * s))) s := by
  have h := ((hasDerivAt_pow 2 s).const_mul m).exp
  convert h using 1
  simp

lemma dd (m : ℝ) : deriv (fun s : ℝ => Real.exp (m * s ^ 2)) = fun s => Real.exp (m * s ^ 2) * (m * (2 * s)) := by
  funext s
  exact (d1 m s).deriv

lemma d2 (m : ℝ) : deriv (deriv (fun s : ℝ => Real.exp (m * s ^ 2))) 0 = 2 * m := by
  rw [dd]
  have h2 : HasDerivAt (fun s : ℝ => m * (2 * s)) (m * 2) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).const_mul m
  have h : HasDerivAt (fun s : ℝ => Real.exp (m * s ^ 2) * (m * (2 * s)))
      (Real.exp (m * 0 ^ 2) * (m * (2 * 0)) * (m * (2 * 0)) + Real.exp (m * 0 ^ 2) * (m * 2)) 0 :=
    (d1 m 0).mul h2
  rw [h.deriv]
  simp
  ring

lemma fun_eq (t x y : ℝ) : (fun s : ℝ => F (t, s * x, s * y)) =
    fun s : ℝ => Real.exp ((x * Real.cos t + y * Real.sin t) ^ 2 * s ^ 2) := by
  funext s
  simp only [F]
  congr 1
  ring

lemma KF (t : ℝ) (a b : V) : K F t a b =
    -(2 * ((a.1*b.2.1-b.1*a.2.1) * Real.cos t + (a.1*b.2.2-b.1*a.2.2) * Real.sin t) ^ 2) := by
  unfold K
  rw [fun_eq, d2]

lemma frame_bound (t : ℝ) (a b : V) (h : frame a b) :
    ((a.1*b.2.1-b.1*a.2.1) * Real.cos t + (a.1*b.2.2-b.1*a.2.2) * Real.sin t) ^ 2 ≤ 1 := by
  obtain ⟨ha, hb, hab⟩ := h
  unfold dot at ha hb hab
  set c1 := a.1*b.2.1-b.1*a.2.1 with hc1
  set c2 := a.1*b.2.2-b.1*a.2.2 with hc2
  have lag : c1 ^ 2 + c2 ^ 2 + (a.2.1*b.2.2-a.2.2*b.2.1) ^ 2 =
      (a.1*a.1+a.2.1*a.2.1+a.2.2*a.2.2) * (b.1*b.1+b.2.1*b.2.1+b.2.2*b.2.2)
        - (a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2) ^ 2 := by
    rw [hc1, hc2]; ring
  rw [ha, hb, hab] at lag
  have cs : (c1 * Real.cos t + c2 * Real.sin t) ^ 2 + (c1 * Real.sin t - c2 * Real.cos t) ^ 2
      = (c1 ^ 2 + c2 ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
  rw [Real.cos_sq_add_sin_sq] at cs
  nlinarith [sq_nonneg (c1 * Real.sin t - c2 * Real.cos t), sq_nonneg (a.2.1*b.2.2-a.2.2*b.2.1)]

end OMA.P_mo_223016

open OMA.P_mo_223016 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223016.main) := by
  intro H
  have hsmooth : ContDiff ℝ ⊤ F := by
    unfold F
    apply ContDiff.exp
    apply ContDiff.pow
    apply ContDiff.add
    · exact (contDiff_fst.comp contDiff_snd).mul (Real.contDiff_cos.comp contDiff_fst)
    · exact (contDiff_snd.comp contDiff_snd).mul (Real.contDiff_sin.comp contDiff_fst)
  have hpos : ∀ p, 0 < F p := fun p => Real.exp_pos _
  have hax : ∀ t : ℝ, F (t, 0, 0) = 1 := by intro t; simp [F]
  have hder : ∀ t x y : ℝ, deriv (fun s : ℝ => F (t, s * x, s * y)) 0 = 0 := by
    intro t x y
    rw [fun_eq, dd]
    simp
  have hv : ∃ v : ℝ → V, ContDiff ℝ ⊤ v ∧ ∀ t, least F t (v t) := by
    refine ⟨fun t => ((0:ℝ), Real.cos t, Real.sin t), ?_, ?_⟩
    · exact contDiff_const.prodMk (Real.contDiff_cos.prodMk Real.contDiff_sin)
    · intro t
      have hfr : frame axis ((0:ℝ), Real.cos t, Real.sin t) := by
        refine ⟨by simp [dot, axis], ?_, by simp [dot, axis]⟩
        simp only [dot]
        nlinarith [Real.cos_sq_add_sin_sq t]
      refine ⟨hfr, ?_⟩
      intro a b hab
      rw [KF, KF]
      have h1 := frame_bound t a b hab
      have h2 : ((axis.1 * ((0:ℝ), Real.cos t, Real.sin t).2.1 - ((0:ℝ), Real.cos t, Real.sin t).1 * axis.2.1) * Real.cos t
          + (axis.1 * ((0:ℝ), Real.cos t, Real.sin t).2.2 - ((0:ℝ), Real.cos t, Real.sin t).1 * axis.2.2) * Real.sin t) = 1 := by
        simp only [axis]
        nlinarith [Real.cos_sq_add_sin_sq t]
      rw [h2]
      linarith
  obtain ⟨v, hvl⟩ := H F hsmooth hpos hax hder hv
  have e0 := (hvl 0).2 axis ((0:ℝ), 1, 0) ⟨by simp [dot, axis], by simp [dot], by simp [dot, axis]⟩
  have e1 := (hvl (Real.pi / 2)).2 axis ((0:ℝ), 0, 1) ⟨by simp [dot, axis], by simp [dot], by simp [dot, axis]⟩
  obtain ⟨hfa, hfv, hfav⟩ := (hvl 0).1
  rw [KF, KF] at e0 e1
  simp only [axis, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two] at e0 e1
  simp only [dot, axis] at hfv hfav
  nlinarith
