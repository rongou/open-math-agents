import OMAStatements.S_mo_285204

open OMA.S_mo_285204

theorem OMA.solution : type_of% @OMA.S_mo_285204.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X
    refine ⟨((fun x => (x, x)), (fun _ => PUnit.unit)), ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    rintro ⟨Δ, ε⟩ ⟨h1, h2⟩
    apply Prod.ext
    · funext x
      exact Prod.ext (h1 x) (h2 x)
    · funext x
      exact Subsingleton.elim _ _
  · intro X H
    have hΔ : ∀ x : X, H.Δ x = (x, x) := fun x => Prod.ext (H.counit_left x) (H.counit_right x)
    refine ⟨hΔ, ?_⟩
    let g : CommGroup X :=
      { mul := H.m
        mul_assoc := H.mul_assoc
        one := H.e
        one_mul := H.one_mul
        mul_one := H.mul_one
        inv := H.S
        inv_mul_cancel := fun x => by
          have h := H.antipode_left x
          rw [H.counit_left, H.counit_right] at h
          exact h
        mul_comm := H.mul_comm }
    exact ⟨g, fun _ _ => rfl, rfl, fun _ => rfl⟩
  · intro X _
    let H₀ : CommHopfType X :=
      { m := (· * ·)
        e := 1
        Δ := fun x => (x, x)
        ε := fun _ => PUnit.unit
        S := (·⁻¹)
        mul_assoc := mul_assoc
        mul_comm := mul_comm
        one_mul := one_mul
        mul_one := mul_one
        counit_left := fun _ => rfl
        counit_right := fun _ => rfl
        antipode_left := fun x => inv_mul_cancel x
        antipode_right := fun x => mul_inv_cancel x }
    refine ⟨H₀, ⟨fun _ _ => rfl, rfl⟩, ?_⟩
    rintro H ⟨hm, he⟩
    have hm_eq : H.m = (· * ·) := funext (fun x => funext (fun y => hm x y))
    have hΔ_eq : H.Δ = fun x => (x, x) :=
      funext (fun x => Prod.ext (H.counit_left x) (H.counit_right x))
    have hε_eq : H.ε = fun _ => PUnit.unit := funext (fun _ => Subsingleton.elim _ _)
    have hS_eq : H.S = (·⁻¹) := by
      funext x
      have h := H.antipode_left x
      rw [H.counit_left, H.counit_right, hm, he] at h
      exact eq_inv_of_mul_eq_one_left h
    cases H
    dsimp only at hm_eq he hΔ_eq hε_eq hS_eq
    subst hm_eq; subst he; subst hΔ_eq; subst hε_eq; subst hS_eq
    rfl
