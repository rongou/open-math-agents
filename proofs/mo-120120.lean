import OMAStatements.S_mo_120120

open Function OMA.S_mo_120120

namespace OMA.P_mo_120120

theorem finite_character {G : Type*} [CommGroup G] [Finite G] {g : G}
    (hg : g ≠ 1) : ∃ ψ : AddChar (Additive G) Circle, ψ (Additive.ofMul g) ≠ 1 := by
  obtain ⟨ψ, hψ⟩ :=
    (AddChar.exists_apply_ne_zero (α := Additive G) (a := Additive.ofMul g)).2 hg
  let χ := AddChar.circleEquivComplex.symm ψ
  refine ⟨χ, fun hχ => hψ ?_⟩
  rw [← AddChar.circleEquivComplex.apply_symm_apply ψ]
  change (χ (Additive.ofMul g) : ℂ) = 1
  simp only [hχ, Circle.coe_one]

noncomputable def coordinateCharacter {X G : Type*} [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (i : X) (ψ : AddChar (Additive G) Circle) :
    PontryaginDual (X → G) :=
  { toFun := fun z => ψ (Additive.ofMul (z i))
    map_one' := ψ.map_zero_eq_one
    map_mul' := fun z w => ψ.map_add_eq_mul (Additive.ofMul (z i)) (Additive.ofMul (w i))
    continuous_toFun :=
      (continuous_of_discreteTopology (f := fun g : G => ψ (Additive.ofMul g))).comp
        (continuous_apply i) }

theorem product_characters_separate {X G : Type*} [CommGroup G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (z : X → G)
    (hz : ∀ χ : PontryaginDual (X → G), χ z = 1) : z = 1 := by
  funext i
  by_contra hi
  obtain ⟨ψ, hψ⟩ := finite_character hi
  exact hψ (hz (coordinateCharacter i ψ))

end OMA.P_mo_120120

open OMA.P_mo_120120

theorem OMA.solution : type_of% @OMA.S_mo_120120.main := by
  intro X G _ _ _ _ _ φ
  constructor
  · intro h x hx hχ
    have him := product_characters_separate (φ x) fun ψ =>
      hχ (PontryaginDual.map φ ψ) ⟨ψ, rfl⟩
    exact h hx (by simp) (by simpa using him)
  · intro h x hx y hy hxy
    have hs : (mulSupport (x / y)).Finite :=
      (hx.union hy).subset (mulSupport_div x y)
    have he : φ (x / y) = 1 := by simp [hxy]
    apply div_eq_one.mp
    apply h (x / y) hs
    rintro χ ⟨ψ, rfl⟩
    rw [PontryaginDual.map_apply, he, map_one]

