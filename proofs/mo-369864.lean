import OMAStatements.S_mo_369864
import Mathlib

-- The quantity cos(phi) * exp(-V(eta)) has derivative zero, hence is constant.
theorem OMA.solution : type_of% @OMA.S_mo_369864.main := by
  intro V φ η hV hφ hη h1 h2
  have hd : ∀ s, HasDerivAt (fun s => Real.cos (φ s) * Real.exp (-V (η s))) 0 s := by
    intro s
    have a := (hφ s).hasDerivAt
    have b := (hη s).hasDerivAt
    have c := (hV (η s)).hasDerivAt
    have hc : HasDerivAt (fun s => V (η s)) (deriv V (η s) * deriv η s) s := c.comp s b
    have h := (a.cos).mul (hc.neg.exp)
    rw [h1 s, h2 s] at h
    have h' : HasDerivAt (fun s => Real.cos (φ s) * Real.exp (-V (η s))) _ s := h
    exact h'.congr_deriv (by ring)
  have hdiff : Differentiable ℝ (fun s => Real.cos (φ s) * Real.exp (-V (η s))) :=
    fun s => (hd s).differentiableAt
  intro s t
  exact is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) s t
