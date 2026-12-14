import OMAStatements.S_mo_237409

open OMA.S_mo_237409

namespace OMA.P_mo_237409

theorem conj_eq {N G : Type*} [Group N] [Group G] (φ : G →* MulAut N)
    (x y : N ⋊[φ] G) :
    SemidirectProduct.inr x.right * y * (SemidirectProduct.inr x.right)⁻¹ =
      groupHemiAct φ x y := by
  ext
  · simp [groupHemiAct, SemidirectProduct.mul_left, SemidirectProduct.inv_left]
  · simp [groupHemiAct]

abbrev hemiRack {R X : Type*} [Rack R] (a : ShelfHom R (Quandle.Conj (Equiv.Perm X))) :
    Rack (X × R) where
  act x y := ((a x.2) y.1, Shelf.act x.2 y.2)
  invAct x y := ((a x.2).symm y.1, Rack.invAct x.2 y.2)
  left_inv x y := by
    simp
  right_inv x y := by
    simp
  self_distrib := by
    intro x y z
    have h : a (Shelf.act x.2 y.2) = a x.2 * a y.2 * (a x.2)⁻¹ := ShelfHom.map_act a
    ext
    · simp [h, Equiv.Perm.mul_apply]
    · exact Shelf.self_distrib

end OMA.P_mo_237409

theorem OMA.solution : type_of% @OMA.S_mo_237409.main := by
  refine ⟨?_, ?_⟩
  · intro R X _ a
    exact ⟨OMA.P_mo_237409.hemiRack a, fun x y => rfl⟩
  · intro N G _ _ φ
    refine ⟨OMA.P_mo_237409.conj_eq φ, ?_, ?_⟩
    · intro h n y
      have := h (SemidirectProduct.inl n) y
      have e : groupHemiAct φ (SemidirectProduct.inl n) y = y := by
        ext <;> simp [groupHemiAct]
      rw [e] at this
      rw [mul_inv_eq_iff_eq_mul] at this
      exact this
    · intro h x y
      have key : ∀ a b : N ⋊[φ] G, (a * b) * y * (a * b)⁻¹ = a * (b * y * b⁻¹) * a⁻¹ := by
        intro a b; simp [mul_assoc]
      have k := key (SemidirectProduct.inl x.left) (SemidirectProduct.inr x.right)
      rw [SemidirectProduct.inl_left_mul_inr_right] at k
      rw [k, (h _ _).eq, mul_inv_cancel_right]
      exact OMA.P_mo_237409.conj_eq φ x y
