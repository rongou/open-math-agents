import OMAStatements.S_arxiv_1909_00689

open OMA.S_arxiv_1909_00689 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  rintro ⟨V, B, i1, i2, i3, i4, D, X, Y, Z, p, q, r, hfin, happrox, hproj, hrange, -, -, -, -, -, -, hcomm⟩
  have key : ∀ n, ∀ v ∈ X n, D.trace v = 0 := by
    intro n
    haveI := hfin n
    set K := (X n).map D.domain.subtype with hK
    let e : X n ≃ₗ[ℂ] K :=
      Submodule.equivMapOfInjective D.domain.subtype (Submodule.injective_subtype _) (X n)
    let L : X n →ₗ[ℂ] B := D.trace.comp (X n).subtype
    have hmem : ∀ x, (p n) x ∈ K := fun x => by
      have := LinearMap.mem_range_self (p n).toLinearMap x
      rw [hrange n] at this; exact this
    let P : V →ₗ[ℂ] K := LinearMap.codRestrict K (p n).toLinearMap hmem
    let G : V →ₗ[ℂ] B := L.comp (e.symm.toLinearMap.comp P)
    have hG : Continuous G := by
      have h1 : Continuous (L.comp e.symm.toLinearMap) := LinearMap.continuous_of_finiteDimensional _
      have h2 : Continuous P := (p n).continuous.subtype_mk _
      exact h1.comp h2
    have hGu : ∀ u : D.domain, G u = r n (D.trace u) := by
      intro u
      obtain ⟨v, hv1, hv2, hv3⟩ := hcomm n u
      rw [← hv3]
      have hw : ((e.symm (P u) : D.domain)) = v := by
        apply Subtype.ext
        have h := congrArg Subtype.val (e.apply_symm_apply (P u))
        have h2 : ((P u : K) : V) = p n u := rfl
        rw [hv1, ← h2, ← h]
        rfl
      simp only [G, L, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply]
      rw [hw]
    have hG0 : (G : V → B) = 0 := by
      apply Continuous.ext_on D.denseZeroTrace hG continuous_const
      rintro _ ⟨u, hu, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker] at hu
      rw [hGu u, hu, map_zero]
      rfl
    intro v hv
    have hpv : p n (v : V) = v := by
      have : (v : V) ∈ LinearMap.range (p n).toLinearMap := by
        rw [hrange n]; exact ⟨v, hv, rfl⟩
      obtain ⟨y, hy⟩ := this
      rw [← hy]
      exact (hproj n).1 y
    have hPv : P v = e ⟨v, hv⟩ := by
      apply Subtype.ext
      simp only [P, LinearMap.codRestrict_apply]
      rw [ContinuousLinearMap.coe_coe, hpv]
      rfl
    have : G v = D.trace v := by
      simp only [G, L, LinearMap.comp_apply, LinearEquiv.coe_coe, hPv, LinearEquiv.symm_apply_apply,
        Submodule.subtype_apply]
    rw [← this, hG0]
    rfl
  obtain ⟨u, hu⟩ : ∃ u, D.trace u ≠ 0 := by
    by_contra h
    push Not at h
    exact D.nonzeroTrace (LinearMap.ext h)
  have hε : 0 < ‖D.trace u‖ := norm_pos_iff.mpr hu
  obtain ⟨n, hn⟩ := (happrox u _ hε).exists
  obtain ⟨v, hv, hlt⟩ := hn
  rw [key n v hv, sub_zero] at hlt
  nlinarith [sq_nonneg ‖(u : V) - (v : V)‖, sq_nonneg ‖D.curl u - D.curl v‖]
