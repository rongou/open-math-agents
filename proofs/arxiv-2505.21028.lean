import OMAStatements.S_arxiv_2505_21028

open OMA.S_arxiv_2505_21028

private theorem cayley_factors (a b x y u v : ℝ)
    (hu : u^2 = (x + a)^2 + y^2) (hv : v^2 = (x - a)^2 + y^2) :
    P a b x y =
      (2*u*v - b*(u+v)) * (2*u*v + b*(u+v)) *
      (2*u*v - b*(u-v)) * (2*u*v + b*(u-v)) := by
  let U := (x + a)^2 + y^2
  let V := (x - a)^2 + y^2
  calc
    P a b x y = (4*U*V - b^2*(U+V))^2 - 4*b^4*U*V := by
      dsimp [P, U, V]
      ring
    _ = _ := by
      change u^2 = U at hu
      change v^2 = V at hv
      rw [← hu, ← hv]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_21028.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b x y hb hU hV h
    let u := Real.sqrt ((x + a)^2 + y^2)
    let v := Real.sqrt ((x - a)^2 + y^2)
    have hu : 0 < u := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hU.symm)
    have hv : 0 < v := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hV.symm)
    have hu2 : u^2 = (x + a)^2 + y^2 := Real.sq_sqrt (by positivity)
    have hv2 : v^2 = (x - a)^2 + y^2 := Real.sq_sqrt (by positivity)
    change 1 / u + 1 / v = 2 / b at h
    field_simp [hu.ne', hv.ne', hb] at h
    have hfactor : 2*u*v - b*(u+v) = 0 := by linear_combination -h
    rw [cayley_factors a b x y u v hu2 hv2, hfactor]
    simp
  · intro x y
    unfold P
    ring
  · intro x y
    unfold P
    ring
  · intro x y
    unfold P
    ring
  · intro x y
    unfold P
    ring
  · intro a ha
    unfold OnCayleyOval
    simp [Real.sqrt_sq ha.le, div_eq_mul_inv]
    ring
  · let s := Real.sqrt (10 : ℝ)
    have hs : s^2 = 10 := Real.sq_sqrt (by norm_num)
    refine (cayley_factors 3 2 (1 - s) 0 (4 - s) (2 + s) ?_ ?_).trans ?_
    · ring
    · ring
    · have hz : 2*(4-s)*(2+s) + 2*((4-s)-(2+s)) = 0 := by
        linear_combination -2*hs
      rw [hz, mul_zero]
  · let s := Real.sqrt (10 : ℝ)
    have hs : s^2 = 10 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs4 : s < 4 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s + 4 by linarith)]
    have h₁ : (1-s+3)^2 + (0 : ℝ)^2 = (4-s)^2 := by ring
    have h₂ : (1-s-3)^2 + (0 : ℝ)^2 = (2+s)^2 := by ring
    intro h
    change 1 / Real.sqrt ((1-s+3)^2 + 0^2) +
      1 / Real.sqrt ((1-s-3)^2 + 0^2) = 2 / 2 at h
    rw [h₁, h₂, Real.sqrt_sq (show 0 ≤ 4-s by linarith),
      Real.sqrt_sq (show 0 ≤ 2+s by linarith)] at h
    field_simp [show 4-s ≠ 0 by linarith, show 2+s ≠ 0 by linarith] at h
    nlinarith
