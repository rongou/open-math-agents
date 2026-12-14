import OMAStatements.S_mo_288744

theorem OMA.solution : type_of% @OMA.S_mo_288744.main := by
  intro H _ _ _ L B U V hL hU hV hU0 hV0
  have hdVLU : ∀ t, HasDerivAt (fun s => V s * L s * U s) 0 t := by
    intro t
    have h1 := ((hV t).mul (hL t)).mul (hU t)
    have h0 : (-(V t * B t) * L t + V t * (B t * L t - L t * B t)) * U t +
        (V * L) t * (B t * U t) = 0 := by
      change (-(V t * B t) * L t + V t * (B t * L t - L t * B t)) * U t +
        V t * L t * (B t * U t) = 0
      noncomm_ring
    rw [← h0]
    exact h1
  have hVLU : ∀ t, V t * L t * U t = L 0 := by
    intro t
    have h := is_const_of_deriv_eq_zero (fun s => (hdVLU s).differentiableAt)
      (fun s => (hdVLU s).deriv) t 0
    rw [hU0, hV0, one_mul, mul_one] at h
    exact h
  have hdVU : ∀ t, HasDerivAt (fun s => V s * U s) 0 t := by
    intro t
    have h1 := (hV t).mul (hU t)
    have h0 : -(V t * B t) * U t + V t * (B t * U t) = 0 := by
      noncomm_ring
    rw [← h0]
    exact h1
  have hVU : ∀ t, V t * U t = 1 := by
    intro t
    have h := is_const_of_deriv_eq_zero (fun s => (hdVU s).differentiableAt)
      (fun s => (hdVU s).deriv) t 0
    rw [hU0, hV0, one_mul] at h
    exact h
  refine ⟨hVLU, hVU, fun t hUV => ?_⟩
  calc
    L t = 1 * L t * 1 := by simp
    _ = (U t * V t) * L t * (U t * V t) := by rw [hUV]
    _ = U t * (V t * L t * U t) * V t := by simp only [mul_assoc]
    _ = U t * L 0 * V t := by rw [hVLU t]
