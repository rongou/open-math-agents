import OMAStatements.S_mo_475173

open OMA.S_mo_475173

theorem OMA.solution : type_of% @OMA.S_mo_475173.main := by
  intro G H _ _ k φ
  constructor
  · rintro ⟨ψ, f, hψ, hφ⟩
    let N : Subgroup G := ψ.ker
    have hN : N.Normal := inferInstance
    have hNker : N ≤ φ.ker := by
      intro g hg
      rw [MonoidHom.mem_ker, hφ, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
    choose g₀ hg₀ using fun i : Fin k => hψ (FreeGroup.of i)
    let s : FreeGroup (Fin k) →* G := FreeGroup.lift g₀
    have hs : ∀ w : FreeGroup (Fin k), ψ (s w) = w := by
      have hcomp : ψ.comp s = MonoidHom.id (FreeGroup (Fin k)) := by
        apply FreeGroup.ext_hom
        intro i
        simp [s, hg₀]
      intro w
      exact congrArg (fun h : FreeGroup (Fin k) →* FreeGroup (Fin k) => h w) hcomp
    let act : FreeGroup (Fin k) →* MulAut N :=
      { toFun := fun w =>
          { toFun := fun n => ⟨s w * n.1 * (s w)⁻¹, by
              rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp n.2,
                mul_one, mul_inv_cancel]⟩
            invFun := fun n => ⟨(s w)⁻¹ * n.1 * s w, by
              rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp n.2,
                mul_one, inv_mul_cancel]⟩
            left_inv := fun n => by
              ext
              simp [mul_assoc]
            right_inv := fun n => by
              ext
              simp [mul_assoc]
            map_mul' := fun a b => by
              ext
              simp [mul_assoc] }
        map_one' := by
          ext n
          simp
        map_mul' := fun w₁ w₂ => by
          ext n
          simp [map_mul, mul_assoc] }
    let e : G ≃* N ⋊[act] FreeGroup (Fin k) :=
      { toFun := fun g =>
          ⟨⟨g * (s (ψ g))⁻¹, by
            rw [MonoidHom.mem_ker, map_mul, map_inv, hs, mul_inv_cancel]⟩, ψ g⟩
        invFun := fun p => p.left.1 * s p.right
        left_inv := fun g => by
          simp [mul_assoc]
        right_inv := fun p => by
          ext
          · simp [map_mul, MonoidHom.mem_ker.mp p.left.2, hs, mul_assoc]
          · simp [map_mul, MonoidHom.mem_ker.mp p.left.2, hs]
        map_mul' := fun g₁ g₂ => by
          ext
          · simp [SemidirectProduct.mul_left, act, map_mul, mul_assoc]
          · simp [SemidirectProduct.mul_right, map_mul] }
    refine ⟨N, hN, act, e, hNker, fun g => ?_⟩
    exact MonoidHom.mem_ker
  · rintro ⟨N, _, act, e, hNker, hNeq⟩
    let ψ : G →* FreeGroup (Fin k) := SemidirectProduct.rightHom.comp e.toMonoidHom
    let f : FreeGroup (Fin k) →* H := φ.comp (e.symm.toMonoidHom.comp SemidirectProduct.inr)
    refine ⟨ψ, f, ?_, ?_⟩
    · intro w
      refine ⟨e.symm ⟨1, w⟩, ?_⟩
      simp [ψ]
    · ext g
      have hmem : g * (e.symm ⟨1, (e g).right⟩)⁻¹ ∈ N := by
        rw [hNeq, map_mul, map_inv, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
          e.apply_symm_apply, mul_inv_cancel]
      have hker : φ (g * (e.symm ⟨1, (e g).right⟩)⁻¹) = 1 := hNker hmem
      rw [map_mul, map_inv, mul_inv_eq_one] at hker
      exact hker
