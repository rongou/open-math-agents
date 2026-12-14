import OMAStatements.S_mo_325948

open OMA.S_mo_325948

theorem OMA.solution : type_of% @OMA.S_mo_325948.main := by
  intro S V _ _ g C δ br D E hg hC hD hE hDm hEm A
  have hA : ∀ x y, A x y = E x y - D x y := fun x y => rfl
  clear_value A
  have hAsym : ∀ x y, A x y = A y x := by
    intro x y
    rw [hA, hA, sub_eq_sub_iff_sub_eq_sub, hE, hD]
  have hE' : ∀ x v, E x v = D x v + A x v := by
    intro x v
    rw [hA]
    abel
  have H : ∀ x y z, g (A x y) (C z) + g (A x z) (C y) = g (endDeriv D C x z) y := by
    intro x y z
    have h5 := hDm x y (C z)
    have h6 := hEm x y z
    have e1 : g (A x z) (C y) = g y (C (A x z)) := by
      rw [← hC]
      exact hg _ _
    have e2 : g (endDeriv D C x z) y = g y (D x (C z)) - g y (C (D x z)) := by
      rw [hg, endDeriv, map_sub]
    rw [e1, e2, hA, hA]
    simp only [map_sub, AddMonoidHom.sub_apply]
    linear_combination h5 - h6
  refine ⟨?_, ?_⟩
  · intro x y z
    have h1 := H x z y
    have h2 := H y z x
    have h3 := H z y x
    rw [hAsym y z, hAsym y x] at h2
    rw [hAsym z x] at h3
    rw [hC]
    linear_combination h1 + h2 - h3
  · intro x y z w
    simp only [curvature, ← hD, hE', map_add, map_sub, AddMonoidHom.add_apply,
      AddMonoidHom.sub_apply]
    ring
