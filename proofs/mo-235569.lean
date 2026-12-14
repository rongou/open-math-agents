import OMAStatements.S_mo_235569
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Group.Units.Defs

theorem OMA.solution : type_of% @OMA.S_mo_235569.main := by
  intro A _ α β
  have hiso : ∀ (γ δ : A ≃+* A),
      (∃ f : A ≃+ A,
          (∀ a x : A, f (a * x) = a * f x) ∧
          (∀ x b : A, f (x * γ b) = f x * δ b)) ↔
        (∃ u : Aˣ, ∀ b : A, δ b = (↑u⁻¹ : A) * γ b * (u : A)) := by
    intro γ δ
    constructor
    · rintro ⟨f, hleft, hright⟩
      let uval : A := f 1
      have hf_eq : ∀ a : A, f a = a * uval := fun a => by
        have h := hleft a 1
        simpa [uval] using h
      let vval : A := f.symm 1
      have hvu : vval * uval = 1 := by
        rw [← hf_eq vval]
        exact f.apply_symm_apply 1
      have huv : uval * vval = 1 := by
        apply f.injective
        rw [hf_eq (uval * vval), mul_assoc, hvu, mul_one]
      let u : Aˣ := ⟨uval, vval, huv, hvu⟩
      refine ⟨u, fun b => ?_⟩
      have h1 : uval * δ b = γ b * uval := by
        have hr := hright 1 b
        rw [one_mul, hf_eq (γ b)] at hr
        exact hr.symm
      calc δ b = (vval * uval) * δ b := by rw [hvu, one_mul]
        _ = vval * (uval * δ b) := by rw [mul_assoc]
        _ = vval * (γ b * uval) := by rw [h1]
        _ = (↑u⁻¹ : A) * γ b * (u : A) := by rw [← mul_assoc]; rfl
    · rintro ⟨u, hu⟩
      let f : A ≃+ A :=
        { toFun := fun x => x * (u : A)
          invFun := fun x => x * (↑u⁻¹ : A)
          left_inv := fun x => by simp [mul_assoc]
          right_inv := fun x => by simp [mul_assoc]
          map_add' := fun x y => add_mul x y (u : A) }
      refine ⟨f, fun a x => by simp [f, mul_assoc], fun x b => ?_⟩
      simp only [f, AddEquiv.coe_mk, Equiv.coe_fn_mk, hu b]
      calc x * γ b * (u : A) = x * ((u : A) * (↑u⁻¹ : A)) * γ b * (u : A) := by simp
        _ = x * (u : A) * ((↑u⁻¹ : A) * γ b * (u : A)) := by simp [mul_assoc]
  refine ⟨hiso α β, ?_, ?_⟩
  · simpa using hiso (RingEquiv.refl A) α
  · dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x c y
      rw [map_mul, mul_assoc]
    · intro a x y
      rw [mul_assoc]
    · intro x y b
      rw [map_mul, mul_assoc]
    · intro M _ B hbal
      refine ⟨{
        toFun := fun z => B z 1
        map_zero' := by simp
        map_add' := fun z₁ z₂ => by simp
      }, ?_, ?_⟩
      · intro x y
        change B (x * α y) 1 = B x y
        have h := hbal x y 1
        simpa using h
      · intro g hg
        ext z
        have h := hg z 1
        simpa using h
