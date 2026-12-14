import OMAStatements.S_mo_162210

open OMA.S_mo_162210

theorem OMA.solution : type_of% @OMA.S_mo_162210.main := by
  intro 𝕜 A B C _ _ _ _ _ _ _ _ _ _ i q hi hq hex
  set N : Submodule 𝕜 B := LinearMap.ker (q : B →ₗ[𝕜] C) with hN
  have hNc : IsClosed (N : Set B) := q.isClosed_ker
  haveI : CompleteSpace N := hNc.completeSpace_coe
  set K : Submodule 𝕜 B := Nᗮ with hK
  let g : K →L[𝕜] C := q.comp K.subtypeL
  have ginj : LinearMap.ker (g : K →ₗ[𝕜] C) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have h1 : ((x : B) - y) ∈ N := by
      simp only [hN, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub]
      have hxy2 : q (x : B) = q (y : B) := hxy
      rw [hxy2, sub_self]
    have h2 : ((x : B) - y) ∈ K := K.sub_mem x.2 y.2
    have h3 : ((x : B) - y) ∈ N ⊓ Nᗮ := ⟨h1, h2⟩
    rw [N.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h3
    exact Subtype.ext h3
  have gsurj : LinearMap.range (g : K →ₗ[𝕜] C) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨b, rfl⟩ := hq c
    obtain ⟨y, hy, z, hz, rfl⟩ := N.exists_add_mem_mem_orthogonal b
    refine ⟨⟨z, hz⟩, ?_⟩
    have hy0 : q y = 0 := hy
    simp [g, map_add, hy0]
  let G := ContinuousLinearEquiv.ofBijective g ginj gsurj
  let s : C →L[𝕜] B := K.subtypeL.comp (G.symm : C →L[𝕜] K)
  have hs : ∀ c, q (s c) = c := by
    intro c
    change G (G.symm c) = c
    exact G.apply_symm_apply c
  have hqi : ∀ a, q (i a) = 0 := fun a => (hex (i a)).mpr ⟨a, rfl⟩
  let f : (A × C) →L[𝕜] B := i.coprod s
  have hf : ∀ z, f z = i z.1 + s z.2 := fun z => by simp [f]
  have finj : LinearMap.ker (f : (A × C) →ₗ[𝕜] B) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    have hxy' : i x.1 + s x.2 = i y.1 + s y.2 := by rw [← hf, ← hf]; exact hxy
    have h2 : x.2 = y.2 := by
      have := congrArg q hxy'
      simpa [map_add, hqi, hs] using this
    have h1 : x.1 = y.1 := by
      rw [h2] at hxy'
      exact hi (add_right_cancel hxy')
    exact Prod.ext h1 h2
  have fsurj : LinearMap.range (f : (A × C) →ₗ[𝕜] B) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro b
    have hk : q (b - s (q b)) = 0 := by rw [map_sub, hs, sub_self]
    obtain ⟨a, ha⟩ := (hex _).mp hk
    refine ⟨(a, q b), ?_⟩
    change f (a, q b) = b
    rw [hf]
    simp only
    rw [ha, sub_add_cancel]
  refine ⟨ContinuousLinearEquiv.ofBijective f finj fsurj, ?_, ?_⟩
  · intro a
    simp [hf]
  · intro z
    simp [hf, map_add, hqi, hs]
