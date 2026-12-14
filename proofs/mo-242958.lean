import OMAStatements.S_mo_242958

open OMA.S_mo_242958

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_242958.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, q⟩ h
    have h2 : q * X ^ 2 = 0 := congrArg Prod.fst h
    have hq : q = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 X_ne_zero)
    subst hq
    simp [f]
  · rintro ⟨x, y, hx, hy, hdx, hdy, hx0, hx1, hy0, hy1⟩
    obtain ⟨hys, hydt, -, hydtz⟩ := hy
    have hd := congrArg Path.dtz hdy
    obtain ⟨hxs, hxdt, hxz, hxdtz⟩ := hx
    have hxs' := hxs (by norm_num)
    have hxdt' := hxdt (by norm_num)
    have hxz' := hxz (by norm_num)
    simp only [diff, prod, hxs', hxdt', hxz'] at hd
    simp at hd
    have hc := eq_C_of_natDegree_eq_zero hd
    have e0 := congrArg Prod.snd hy0
    have e1 := congrArg Prod.snd hy1
    simp only [endpoint] at e0 e1
    rw [hc] at e0 e1
    simp at e0 e1
    rw [e0] at e1
    exact zero_ne_one e1
  · rintro ⟨p, q⟩ h
    have h2 : q * X ^ 2 = 0 := congrArg Prod.fst h
    have hq : q = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h (pow_ne_zero 2 X_ne_zero)
    subst hq
    refine ⟨p.coeff 0, (divX p).coeff 0, (0, divX (divX p)), ?_⟩
    have e1 := X_mul_divX_add p
    have e2 := X_mul_divX_add (divX p)
    simp only [d, Prod.mk_add_mk, add_zero, Prod.mk.injEq, and_true]
    linear_combination (-1 : ℚ[X]) * e1 - X * e2
