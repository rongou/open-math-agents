import OMAStatements.S_mo_311811

-- Dirichlet principle as in https://mathoverflow.net/a/314164.

open MeasureTheory Set
open scoped RealInnerProductSpace

open OMA.S_mo_311811

namespace OMA.P_mo_311811

theorem energy {n} (f : Lp (Ambient n) 2 (ballMeasure n)) :
    (∫ x, ‖f x‖ ^ 2 ∂ballMeasure n) = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

end OMA.P_mo_311811

open OMA.P_mo_311811 in
theorem OMA.solution : type_of% @OMA.S_mo_311811.main := by
  intro n u v harmonic boundary
  let w := u.weakGrad - affineGrad u
  -- Orthogonality against gradients of test functions extends to their closure.
  let Z : Set (Lp ℝ 2 (ballMeasure n) × Lp (Ambient n) 2 (ballMeasure n)) :=
    {p | ⟪v.weakGrad, p.2⟫ = 0}
  have closed : IsClosed Z :=
    isClosed_eq (continuous_const.inner continuous_snd) continuous_const
  have tests : testPairs n ⊆ Z := by
    rintro p ⟨φ, hφ, _, grad⟩
    change ⟪v.weakGrad, p.2⟫ = 0
    rw [L2.inner_def]
    exact (integral_congr_ae (grad.mono fun x hx => by rw [hx])).trans (harmonic φ hφ)
  have orthogonal := closure_minimal tests closed boundary
  change ⟪v.weakGrad, w - v.weakGrad⟫ = 0 at orthogonal
  rw [inner_sub_right, real_inner_self_eq_norm_sq, sub_eq_zero] at orthogonal
  have inner_eq : ⟪w, v.weakGrad⟫ = ‖v.weakGrad‖ ^ 2 :=
    (real_inner_comm v.weakGrad w).trans orthogonal
  have bound : ‖v.weakGrad‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    linarith [norm_sub_sq_real w v.weakGrad, sq_nonneg ‖w - v.weakGrad‖, inner_eq]
  have ha : affineGrad u =ᵐ[ballMeasure n] fun _ => meanGrad u :=
    (memLp_const (meanGrad u)).coeFn_toLp
  have hw : w =ᵐ[ballMeasure n] fun x => u.weakGrad x - meanGrad u := by
    filter_upwards [Lp.coeFn_sub u.weakGrad (affineGrad u), ha] with x hx hax
    change w x = u.weakGrad x - meanGrad u
    exact hx.trans (congrArg (u.weakGrad x - ·) hax)
  rw [energy]
  exact bound.trans_eq ((energy w).symm.trans (integral_congr_ae (hw.mono fun _ hx => congrArg (fun v => ‖v‖ ^ 2) hx)))
