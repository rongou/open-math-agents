import OMAStatements.S_mo_397061
import Mathlib
open OMA.S_mo_397061 MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397061.main) := by
  intro h
  let p : P := X 1 + X 1 + X 0 * X 1 ^ 2
  have hv (z : ℂ × ℂ) : value p z = 2*z.2 + z.1*z.2^2 := by simp [value,p]; ring
  have hd (z : ℂ × ℂ) : value (pderiv 1 p) z = 2*(1+z.1*z.2) := by
    simp [value,p]; ring
  have hm : Set.MapsTo (morph p) U U := by
    intro z hz
    change 1 + z.1 * value p z ≠ 0
    rw [hv, show 1 + z.1*(2*z.2+z.1*z.2^2) = (1+z.1*z.2)^2 by ring]
    exact pow_ne_zero _ hz
  have hi := h p hm (fun z hz => by rw [hd]; exact mul_ne_zero (by norm_num) hz)
  have he := @hi (1,0) (by norm_num [U]) (1,-2) (by norm_num [U]) (by norm_num [morph,hv])
  norm_num at he
