import OMAStatements.S_mo_289913

open OMA.S_mo_289913
open InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K _ _ _ hIJ T hT hN
  have intoOrthogonal (A : E ≃ₗᵢ[ℝ] E) (hA : IsotropicOn A T)
      (x : E) (hx : x ∈ T) : A x ∈ Tᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [real_inner_comm]
    exact hA x hx y hy
  have hbot : T = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have h := hN.1 (J x) (intoOrthogonal J hT.2.1 x hx)
      (K x) (intoOrthogonal K hT.2.2 x hx)
    rw [hIJ] at h
    have hxzero : x = 0 := K.injective (by simpa using h)
    simp [hxzero]
  have hNtop : IsotropicOn I (⊤ : Submodule ℝ E) := by
    simpa [hbot] using hN.1
  have hz (x : E) : x = 0 := by
    have h := hNtop x (Submodule.mem_top) (I x) (Submodule.mem_top)
    apply I.injective
    simpa using h
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩
