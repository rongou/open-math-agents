import OMAReductions.R_mo_292721_R1

-- Step mo-292721.R1.H1: hypothesis H1 of reduction mo-292721.R1
-- Credit: @scipher888 (reduction by @LordMike)

theorem OMA.solution : OMA.R_mo_292721_R1.H1 := by
  intro G _ _ H _ hN ⟨x, hx⟩ _
  refine ⟨x, fun g => ?_⟩
  let φ : G →* G := (MulAut.conj g).toMonoidHom
  have hmap_top : (⊤ : Subgroup G).map φ = ⊤ :=
    Subgroup.map_top_of_surjective φ (MulAut.conj g).surjective
  have hmap_H : H.map φ = H := by
    ext y
    simp only [Subgroup.mem_map, φ, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact hN.conj_mem h hh g
    · intro hy
      refine ⟨g⁻¹ * y * g, ?_, by group⟩
      simpa using hN.conj_mem y hy g⁻¹
  have hmap_z : (Subgroup.zpowers x).map φ = Subgroup.zpowers (g * x * g⁻¹) := by
    rw [MonoidHom.map_zpowers]
    rfl
  calc
    H ⊔ Subgroup.zpowers (g * x * g⁻¹)
      = H.map φ ⊔ (Subgroup.zpowers x).map φ := by rw [hmap_H, hmap_z]
    _ = (H ⊔ Subgroup.zpowers x).map φ := (Subgroup.map_sup H (Subgroup.zpowers x) φ).symm
    _ = (⊤ : Subgroup G).map φ := by rw [hx]
    _ = ⊤ := hmap_top
