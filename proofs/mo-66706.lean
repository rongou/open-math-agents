import OMAStatements.S_mo_66706
import Mathlib.Tactic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66706.main) := by
  intro h
  have hd : ∀ z : ℝ, deriv (fun x : ℝ => Real.exp (-x)) z = -Real.exp (-z) := by
    intro z
    have := ((hasDerivAt_neg z).exp)
    rw [this.deriv]; ring
  have hfun : deriv (fun x : ℝ => Real.exp (-x)) = fun z => -Real.exp (-z) := funext hd
  have hd2 : ∀ z : ℝ, deriv (fun x : ℝ => -Real.exp (-x)) z = Real.exp (-z) := by
    intro z
    have h0 : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-z)) z := by
      have := ((hasDerivAt_neg z).exp).neg
      rw [show Real.exp (-z) = -(Real.exp (-z) * -1) by ring]
      exact this
    rw [h0.deriv]
  have hu : OMA.S_mo_66706.IsLHarmonicOnDisc (fun x _ => Real.exp (-x)) := by
    intro x y _
    simp only [OMA.S_mo_66706.driftedLaplacian]
    rw [hfun, hd2]
    simp
  have := h _ hu 0 0 (by norm_num)
  simp only [OMA.S_mo_66706.driftedLaplacian, OMA.S_mo_66706.rot90, neg_neg] at this
  simp [Real.deriv_exp] at this
