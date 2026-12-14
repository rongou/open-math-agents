import OMAStatements.S_mo_505990

open OMA.S_mo_505990

namespace OMA.P_mo_505990

lemma d1 : deriv (fun x : ℝ => 2 + Real.cos x) = fun x => -Real.sin x := by
  funext x
  exact ((Real.hasDerivAt_cos x).const_add 2).deriv

lemma d2 : deriv (fun x : ℝ => -Real.sin x) = fun x => -Real.cos x := by
  funext x
  exact (Real.hasDerivAt_sin x).neg.deriv

end OMA.P_mo_505990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505990.main) := by
  intro h
  have hpos : ∀ x : ℝ, 0 < 2 + Real.cos x := fun x => by
    have := Real.neg_one_le_cos x; linarith
  have hcd : ContDiff ℝ ⊤ (fun x : ℝ => 2 + Real.cos x) :=
    contDiff_const.add Real.contDiff_cos
  have hper : Function.Periodic (fun x : ℝ => 2 + Real.cos x) (2 * Real.pi) := by
    intro x; simp [Real.cos_add_two_pi]
  have key := h _ hcd hper hpos 0
  have hfun : (fun t => (2 + Real.cos t) * (deriv (fun x : ℝ => 2 + Real.cos x) t / (2 + Real.cos t)))
      = fun t => -Real.sin t := by
    funext t
    rw [OMA.P_mo_505990.d1]
    have := (hpos t).ne'
    field_simp
  unfold codiffLee ddCtop thetaX at key
  beta_reduce at key
  rw [hfun, OMA.P_mo_505990.d1, OMA.P_mo_505990.d2] at key
  simp at key
  norm_num at key
