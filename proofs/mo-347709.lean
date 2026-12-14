import OMAStatements.S_mo_347709

open OMA.S_mo_347709

theorem OMA.solution : type_of% @OMA.S_mo_347709.main := by
  classical
  intro p G _ _ hp A _ ha s hs
  have alg (a b c r t : G) :
      a * (r * b * r⁻¹) * (r * t * c⁻¹) =
        (a * r) * (b * t) * c⁻¹ := by group
  constructor
  · rintro ⟨H, hH⟩
    let e := hH.symm.QuotientMulEquiv
    let f : G ⧸ A →* G := H.subtype.comp e.toMonoidHom
    have hf (q : G ⧸ A) : QuotientGroup.mk' A (f q) = q := by
      exact hH.symm.quotientGroupMk_leftQuotientEquiv q
    let u (q : G ⧸ A) : A :=
      ⟨f q * (s q)⁻¹, (QuotientGroup.eq_one_iff _).mp (by
        change QuotientGroup.mk' A (f q * (s q)⁻¹) = 1
        rw [map_mul, map_inv, hf, hs, mul_inv_cancel])⟩
    have hu (q : G ⧸ A) : (u q : G) * s q = f q := by
      change f q * (s q)⁻¹ * s q = f q
      group
    refine ⟨u, fun x y => ?_⟩
    rw [alg, hu, hu, ← map_mul]
  · rintro ⟨u, hu⟩
    let f (q : G ⧸ A) : G := (u q : G) * s q
    have hf (q : G ⧸ A) : QuotientGroup.mk' A (f q) = q := by
      change QuotientGroup.mk' A ((u q : G) * s q) = q
      rw [map_mul, hs]
      have h : QuotientGroup.mk' A (u q : G) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (u q).property
      rw [h, one_mul]
    have hm (x y : G ⧸ A) : f (x * y) = f x * f y := by
      have h := hu x y
      rw [alg] at h
      change f x * f y * (s (x * y))⁻¹ = (u (x * y) : G) at h
      calc
        f (x * y) = (u (x * y) : G) * s (x * y) := rfl
        _ = (f x * f y * (s (x * y))⁻¹) * s (x * y) := by rw [h]
        _ = f x * f y := by group
    let F : G ⧸ A →* G :=
      { toFun := f
        map_one' := by
          have h := hm 1 1
          rw [one_mul] at h
          exact mul_left_cancel (show f 1 * f 1 = f 1 * 1 by rw [mul_one, ← h])
        map_mul' := hm }
    refine ⟨F.range, Subgroup.IsComplement'.symm ?_⟩
    change Subgroup.IsComplement (Set.range f) A
    exact Subgroup.isComplement_range_left hf
