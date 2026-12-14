import OMAReductions.R_arxiv_2110_09029_R1

-- Proof of step arxiv-2110.09029.R1.H1: degree-1 ordered polynomial identities
-- for fixed-point-free automorphisms force G to be abelian (Fitting height <= 1).
-- Credit: @dynamicwebpaige

theorem OMA.solution : OMA.R_arxiv_2110_09029_R1.H1 := by
  intro f hdeg
  have hf : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    exact absurd hdeg (by decide)
  have ha1 : f.coeff 1 ≠ 0 := by
    rw [← hdeg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨(f.coeff 1).natAbs, Int.natAbs_pos.mpr ha1, ?_⟩
  intro G _ _ α hfpf hcop hid
  have hrel : ∀ g : G, (α g) ^ (f.coeff 1) = g ^ (-f.coeff 0) := by
    intro g
    have hg := hid g
    rw [hdeg] at hg
    simp only [Nat.reduceAdd, List.range_succ, List.range_zero, List.map_append, List.map_cons,
      List.map_nil, List.prod_append, List.prod_cons, List.prod_nil, pow_zero, pow_one,
      MulAut.one_apply, mul_one, one_mul] at hg
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_right hg
  obtain ⟨u, hu⟩ := OMA.R_arxiv_2110_09029_R1.exists_zpow_left_inv_of_coprime (G := G) hcop
  let c : ℤ := (-f.coeff 0) * u
  have hα_pow : ∀ g : G, α g = g ^ c := by
    intro g
    calc α g = ((α g) ^ (f.coeff 1)) ^ u := (hu (α g)).symm
      _ = (g ^ (-f.coeff 0)) ^ u := by rw [hrel g]
      _ = g ^ c := by rw [← zpow_mul]
  have hcomm_diff : ∀ g h : G, (g⁻¹ * α g) * α h = α h * (g⁻¹ * α g) := by
    intro g h
    have hconj : g * α h * g⁻¹ = α g * α h * (α g)⁻¹ := by
      calc g * α h * g⁻¹ = g * h ^ c * g⁻¹ := by rw [hα_pow h]
        _ = (MulAut.conj g) (h ^ c) := rfl
        _ = ((MulAut.conj g) h) ^ c := map_zpow (MulAut.conj g) h c
        _ = (g * h * g⁻¹) ^ c := rfl
        _ = α (g * h * g⁻¹) := (hα_pow (g * h * g⁻¹)).symm
        _ = α g * α h * (α g)⁻¹ := by simp
    calc (g⁻¹ * α g) * α h = g⁻¹ * (α g * α h * (α g)⁻¹) * α g := by group
      _ = g⁻¹ * (g * α h * g⁻¹) * α g := by rw [← hconj]
      _ = α h * (g⁻¹ * α g) := by group
  have hcomm : ∀ x y : G, x * y = y * x := by
    intro x y
    obtain ⟨g, rfl⟩ := (OMA.R_arxiv_2110_09029_R1.inv_mul_aut_bijective α hfpf).2 x
    obtain ⟨h, rfl⟩ := α.surjective y
    exact hcomm_diff g h
  rw [OMA.R_arxiv_2110_09029_R1.irr_eq_one_of_natDegree_eq_one hdeg]
  exact OMA.R_arxiv_2110_09029_R1.fittingHeightLE_one_of_comm G hcomm
