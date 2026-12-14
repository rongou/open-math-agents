import OMAStatements.S_mo_436583

open CategoryTheory OMA.S_mo_436583

theorem OMA.solution : type_of% @OMA.S_mo_436583.main := by
  rintro p _ G _ _ ⟨_, F, _⟩
  let X : Rep p G := ⟨1⟩
  let u : SL₂ p := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let s : X ⟶ X := ⟨u, fun _ => (mul_one u).trans (one_mul u).symm⟩
  have h : s = 𝟙 X := F.map_injective (Subsingleton.elim _ _)
  have he := congrArg (fun f : X ⟶ X => f.val.val 0 1) h
  exact one_ne_zero (show (1 : ℚ_[p]) = 0 from he)
