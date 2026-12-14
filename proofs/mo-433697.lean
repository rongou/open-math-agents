import OMAStatements.S_mo_433697
open OMA.S_mo_433697 WeierstrassCurve WeierstrassCurve.Affine

theorem OMA.solution : type_of% @OMA.S_mo_433697.main := by
  constructor
  · constructor
    norm_num [E, Δ, b₂, b₄, b₆, b₈, isUnit_iff_ne_zero]
  refine ⟨by decide, ?_⟩
  intro K _ _ _ ord h3 hm hs
  let W := (E.baseChange K).toAffine
  have hn : W.Nonsingular 0 0 := by
    norm_num [nonsingular_iff, equation_iff, W, E, WeierstrassCurve.baseChange, WeierstrassCurve.map]
  obtain ⟨P,hP⟩ := hs (.some 0 0 hn)
  cases P with
  | zero => contradiction
  | some x y h =>
    change Point.some x y h + Point.some x y h = _ at hP
    by_cases hy : y = W.negY x y
    · rw [Point.add_self_of_Y_eq hy] at hP
      contradiction
    rw [Point.add_of_Y_ne hy] at hP
    have hx := (Point.some.inj hP).1
    have heq := (equation_iff x y).mp h.1
    change W.addX x x (W.slope x x y y) = 0 at hx
    simp only [Affine.slope, if_neg hy] at hx
    simp [W,E,WeierstrassCurve.baseChange,WeierstrassCurve.map, addX,negY] at hy hx heq
    have hy0 : y ≠ 0 := by
      intro hy0
      subst y
      simp at hy
    field_simp [hy0] at hx
    have hh : (x^2-3)^2 = 0 := by linear_combination hx + 8*x*heq
    have hsq : x*x = 3 := by simpa [pow_two] using sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hh)
    have hne : x ≠ 0 := by intro h0; subst x; norm_num at hsq
    have hv := hm x x hne hne
    rw [hsq,h3] at hv
    omega
