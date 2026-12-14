import OMAStatements.S_mo_466820
import Mathlib

/-!
If `X' = -X/t` on the positive half-line then `t * X t` has zero derivative there, hence is
constant on the (open, connected) half-line, so `X t = X 1 / t`. Conversely `c / t` has derivative
`-c / t^2 = -(c / t) / t`, and `X` agrees with it near every positive `t`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466820.main := by
  intro X
  constructor
  · intro h
    have hY : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => t * X t) 0 t := by
      intro t ht
      have h1 := (hasDerivAt_id t).mul (h t ht)
      have h2 : (1 : ℝ) * X t + t * (-(X t) / t) = 0 := by
        linear_combination (-(X t)) * (mul_inv_cancel₀ ht.ne')
      exact h1.congr_deriv h2
    have hconst : ∀ t : ℝ, 0 < t → t * X t = 1 * X 1 := by
      intro t ht
      exact isOpen_Ioi.is_const_of_deriv_eq_zero (s := Set.Ioi (0 : ℝ)) (f := fun t => t * X t)
        isPreconnected_Ioi
        (fun x hx => (hY x hx).differentiableAt.differentiableWithinAt)
        (fun x hx => (hY x hx).deriv) (Set.mem_Ioi.mpr ht)
        (Set.mem_Ioi.mpr one_pos)
    refine ⟨X 1, fun t ht => ?_⟩
    rw [eq_div_iff ht.ne']
    linear_combination hconst t ht
  · rintro ⟨c, hc⟩ t ht
    have h2 := (hasDerivAt_inv ht.ne').const_mul c
    have h3 : c * -(t ^ 2)⁻¹ = -(X t) / t := by
      rw [hc t ht]
      ring
    refine (h2.congr_deriv h3).congr_of_eventuallyEq ?_
    refine (eventually_gt_nhds ht).mono fun s hs => ?_
    show X s = c * s⁻¹
    rw [hc s hs, div_eq_mul_inv]
