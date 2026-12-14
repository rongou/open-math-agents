import OMAStatements.S_arxiv_2501_03025

open OMA.S_arxiv_2501_03025
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main := by
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hspanA hspanB g q hinner
  obtain ⟨IA, hIA_sub, hIA_span, hIA_ind⟩ := exists_linearIndependent ℝ A
  have hIA_top : Submodule.span ℝ IA = ⊤ := hIA_span.trans hspanA
  let bA : Module.Basis IA ℝ E := Module.Basis.mk hIA_ind (by simpa [Subtype.range_coe_subtype] using hIA_top)
  obtain ⟨IB, hIB_sub, hIB_span, hIB_ind⟩ := exists_linearIndependent ℝ B
  have hIB_top : Submodule.span ℝ IB = ⊤ := hIB_span.trans hspanB
  let bB : Module.Basis IB ℝ E := Module.Basis.mk hIB_ind (by simpa [Subtype.range_coe_subtype] using hIB_top)
  let G0 : E →ₗ[ℝ] E := bA.constr ℝ (fun i => (g ⟨i.1, hIA_sub i.2⟩ : E))
  let Q0 : E →ₗ[ℝ] E := bB.constr ℝ (fun j => (q ⟨j.1, hIB_sub j.2⟩ : E))
  have hG0_bA : ∀ i : IA, G0 i.1 = (g ⟨i.1, hIA_sub i.2⟩ : E) := by
    intro i
    have := bA.constr_basis ℝ (fun i : IA => (g ⟨i.1, hIA_sub i.2⟩ : E)) i
    simpa [G0, bA] using this
  have hQ0_bB : ∀ j : IB, Q0 j.1 = (q ⟨j.1, hIB_sub j.2⟩ : E) := by
    intro j
    have := bB.constr_basis ℝ (fun j : IB => (q ⟨j.1, hIB_sub j.2⟩ : E)) j
    simpa [Q0, bB] using this
  have hQadjG0 : Q0.adjoint ∘ₗ G0 = LinearMap.id := by
    apply bA.ext
    intro i
    apply ext_inner_right ℝ
    intro y
    have hy : y ∈ Submodule.span ℝ IB := by rw [hIB_top]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro w hw
      have hwB : w ∈ B := hIB_sub hw
      simp only [LinearMap.comp_apply, LinearMap.id_apply, bA, Module.Basis.mk_apply]
      rw [LinearMap.adjoint_inner_left, hG0_bA i, hQ0_bB ⟨w, hw⟩]
      exact (hinner ⟨i.1, hIA_sub i.2⟩ ⟨w, hwB⟩).symm
    · simp
    · intro u v _ _ hu hv
      simp only [inner_add_right, hu, hv]
    · intro c u _ hu
      simp only [inner_smul_right, hu]
  have hG0_inj : Function.Injective G0 := Function.LeftInverse.injective (g := Q0.adjoint) (fun x => LinearMap.congr_fun hQadjG0 x)
  have hG0_surj : Function.Surjective G0 := LinearMap.injective_iff_surjective.1 hG0_inj
  have hG0Qadj : G0 ∘ₗ Q0.adjoint = LinearMap.id := by
    ext x
    obtain ⟨y, rfl⟩ := hG0_surj x
    have hy := LinearMap.congr_fun hQadjG0 y
    simpa using congrArg G0 hy
  let G : E ≃ₗ[ℝ] E := LinearEquiv.ofLinear G0 Q0.adjoint hG0Qadj hQadjG0
  have hG_symm : G.symm.toLinearMap = Q0.adjoint := rfl
  have hQ_eq : Q0 = G.symm.toLinearMap.adjoint := by
    rw [hG_symm, LinearMap.adjoint_adjoint]
  have hQ0_inv : Q0 ∘ₗ G0.adjoint = LinearMap.id := by
    have := congrArg LinearMap.adjoint hG0Qadj
    simpa [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint] using this
  have hGadj_inj : Function.Injective G0.adjoint := Function.LeftInverse.injective (g := Q0) (fun x => LinearMap.congr_fun hQ0_inv x)
  have hGadj_surj : Function.Surjective G0.adjoint := LinearMap.injective_iff_surjective.1 hGadj_inj
  have hGadj_Q0 : G0.adjoint ∘ₗ Q0 = LinearMap.id := by
    ext x
    obtain ⟨y, rfl⟩ := hGadj_surj x
    have hy := LinearMap.congr_fun hQ0_inv y
    simpa using congrArg G0.adjoint hy
  let Q : E ≃ₗ[ℝ] E := LinearEquiv.ofLinear Q0 G0.adjoint hQ0_inv hGadj_Q0
  refine ⟨G, Q, ?_, ?_, hQ_eq⟩
  · intro a
    apply ext_inner_right ℝ
    intro y
    have hy : Q.symm y ∈ Submodule.span ℝ IB := by rw [hIB_top]; trivial
    have h_eq : ∀ z, ⟪G a, Q z⟫_ℝ = ⟪(g a : E), Q z⟫_ℝ := by
      intro z
      have hz : z ∈ Submodule.span ℝ IB := by rw [hIB_top]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro w hw
        have hGw : ⟪G a, Q w⟫_ℝ = ⟪(a : E), w⟫_ℝ := by
          have : ⟪G a, Q w⟫_ℝ = ⟪Q0.adjoint (G0 a), w⟫_ℝ := by
            rw [LinearMap.adjoint_inner_left]; rfl
          rw [this]
          have hid := LinearMap.congr_fun hQadjG0 (a : E)
          simpa using congrArg (fun u => ⟪u, w⟫_ℝ) hid
        rw [hGw]; change ⟪(a : E), w⟫_ℝ = ⟪(g a : E), Q0 w⟫_ℝ; rw [hQ0_bB ⟨w, hw⟩]
        exact hinner a ⟨w, hIB_sub hw⟩
      · simp
      · intro u v _ _ hu hv
        simp only [map_add, inner_add_right, hu, hv]
      · intro c u _ hu
        simp only [map_smul, inner_smul_right, hu]
    simpa using h_eq (Q.symm y)
  · intro b
    apply ext_inner_left ℝ
    intro y
    have h_eq : ∀ z, ⟪G z, Q b⟫_ℝ = ⟪G z, (q b : E)⟫_ℝ := by
      intro z
      have hz : z ∈ Submodule.span ℝ IA := by rw [hIA_top]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · intro w hw
        have hGb : ⟪G w, Q b⟫_ℝ = ⟪w, (b : E)⟫_ℝ := by
          have : ⟪G w, Q b⟫_ℝ = ⟪Q0.adjoint (G0 w), (b : E)⟫_ℝ := by
            rw [LinearMap.adjoint_inner_left]; rfl
          rw [this]
          have hid := LinearMap.congr_fun hQadjG0 w
          simpa using congrArg (fun u => ⟪u, (b : E)⟫_ℝ) hid
        rw [hGb]; change ⟪w, (b : E)⟫_ℝ = ⟪G0 w, (q b : E)⟫_ℝ; rw [hG0_bA ⟨w, hw⟩]
        exact hinner ⟨w, hIA_sub hw⟩ b
      · simp
      · intro u v _ _ hu hv
        simp only [map_add, inner_add_left, hu, hv]
      · intro c u _ hu
        simp only [map_smul, inner_smul_left, hu]
    simpa using h_eq (G.symm y)

