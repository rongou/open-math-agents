import OMAStatements.S_mo_431639

theorem OMA.solution : type_of% @OMA.S_mo_431639.main := by
  intro a b lam x
  have hd (m t : ℝ) : HasDerivAt (fun t => Real.exp (m*t)) (Real.exp (m*t)*m) t := by
    simpa using ((hasDerivAt_id t).const_mul m).exp
  have h₁ : deriv (fun t => a * Real.exp (lam*t) + b * Real.exp (-lam*t)) =
      fun t => (a*lam) * Real.exp (lam*t) + (b*(-lam)) * Real.exp (-lam*t) := by
    funext t
    have h := ((hd lam t).const_mul a).add ((hd (-lam) t).const_mul b)
    calc
      _ = _ := h.deriv
      _ = _ := by ring
  rw [h₁]
  have h := ((hd lam x).const_mul (a*lam)).add ((hd (-lam) x).const_mul (b*(-lam)))
  have hx : deriv (fun t => a * lam * Real.exp (lam*t) + b * (-lam) * Real.exp (-lam*t)) x = _ := h.deriv
  rw [hx]
  ring
