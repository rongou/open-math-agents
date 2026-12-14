import OMAStatements.S_mse_5109464

open OMA.S_mse_5109464

set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mse_5109464.main := by
  intro t
  have a : t^2+1 ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro b
    unfold onCurve parameter
    dsimp
    generalize j : t^2+2*t-1 = A at b ⊢
    field_simp [a,b]
    subst A
    ring
  · intro h
    have c : t-1 ≠ 0 := sub_ne_zero.mpr h
    unfold onCurve parameter
    dsimp
    field_simp [a,c]
    ring
  · intro d e
    have f : t+1 ≠ 0 := by intro hz; apply e; linarith
    have g : 1+t ≠ 0 := add_comm 1 t ▸ f
    unfold onCurve parameter
    dsimp
    field_simp [a,d,f,g]
    ring
