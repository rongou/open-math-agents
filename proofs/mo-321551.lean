import OMAStatements.S_mo_321551

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hρ hmod x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    le_inf (sup_le_sup_left inf_le_left x) (sup_le hxz inf_le_right)
  have e1 := hmod x (y ⊓ z)
  have e2 := hmod (x ⊔ y) z
  have e3 := hmod x y
  have e4 := hmod y z
  have h5 : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [inf_comm y z, ← inf_assoc, inf_eq_left.mpr hxz]
  have h6 : x ⊔ y ⊔ z = y ⊔ z := by
    rw [sup_comm x y, sup_assoc, sup_eq_right.mpr hxz]
  rw [h5] at e1
  rw [h6] at e2
  by_contra hne
  have hlt := lt_of_le_of_ne hle hne
  have := hρ hlt
  omega
