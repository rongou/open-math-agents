import OMAStatements.S_mo_333751

open OMA.S_mo_333751

theorem OMA.solution : type_of% @OMA.S_mo_333751.main := by
  intro k _ G _ _ V _ _ _ _
  refine ⟨?_, fun x y z => leibniz_lie x y z⟩
  refine ⟨{
    toFun := fun f => ⟨f.toLinearMap ∘ₗ LinearMap.snd k G V, ?_, ?_⟩
    invFun := fun d =>
      { toLinearMap := d.1 ∘ₗ LinearMap.inr k G V
        map_lie' := by
          intro x m
          obtain ⟨d, hd0, hd⟩ := d
          have h := hd x 0 0 m
          simp only [hd0, lie_zero, zero_lie, sub_zero] at h
          exact h }
    left_inv := ?_
    right_inv := ?_ }, ?_⟩
  · intro x
    show f (0 : V) = 0
    exact map_zero f
  · intro x y m n
    show f (⁅x, n⁆ - ⁅y, m⁆) = ⁅x, f n⁆ - ⁅y, f m⁆
    rw [map_sub, LieModuleHom.map_lie, LieModuleHom.map_lie]
  · intro f
    ext m
    rfl
  · rintro ⟨d, hd0, hd⟩
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨x, m⟩
    show d (0, m) = d (x, m)
    have h1 : ((x, m) : G × V) = (x, 0) + (0, m) := by simp
    rw [h1, map_add, hd0, zero_add]
  · intro f x m
    rfl
