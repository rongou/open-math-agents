import OMAStatements.S_mo_401567
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401567.main) := by
  rintro h
  rcases h with ⟨z, hz⟩
  rcases z with ⟨q, u, v, w⟩
  rcases hz OMA.S_mo_401567.xF with ⟨a, b, c, d, hx⟩
  rcases hz OMA.S_mo_401567.yF with ⟨a', b', c', d', hy⟩
  have hx_x := congrArg OMA.S_mo_401567.Fiber.x hx
  have hx_y := congrArg OMA.S_mo_401567.Fiber.y hx
  have hy_y := congrArg OMA.S_mo_401567.Fiber.y hy
  simp [OMA.S_mo_401567.xF, OMA.S_mo_401567.yF,
    OMA.S_mo_401567.addF, OMA.S_mo_401567.smulF,
    OMA.S_mo_401567.mulF, OMA.S_mo_401567.oneF] at hx_x hx_y hy_y
  have hx_x' : 1 = u * (b + c * (q * 2) + d * (q * q * 3)) := by
    linear_combination hx_x
  have hx_y' : 0 = v * (b + c * (q * 2) + d * (q * q * 3)) := by
    linear_combination hx_y
  have hy_y' : 1 = v * (b' + c' * (q * 2) + d' * (q * q * 3)) := by
    linear_combination hy_y
  have ht : b + c * (q * 2) + d * (q * q * 3) ≠ 0 := by
    intro ht
    rw [ht, mul_zero] at hx_x'
    exact one_ne_zero hx_x'
  have hv : v = 0 := (mul_eq_zero.mp hx_y'.symm).resolve_right ht
  rw [hv, zero_mul] at hy_y'
  exact one_ne_zero hy_y'
