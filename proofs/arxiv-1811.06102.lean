import OMAStatements.S_arxiv_1811_06102

open OMA.S_arxiv_1811_06102

theorem OMA.solution : type_of% @OMA.S_arxiv_1811_06102.main := by
  intro M V _ _ _ j g N hj hN hg C
  obtain ⟨S, hS⟩ : ∃ S : Module.End ℤ M, S = ∑ i ∈ Finset.range N, g ^ i := ⟨_, rfl⟩
  have hS1 : S * (1 - g) = 0 := by
    rw [hS, geom_sum_mul_neg, hg, sub_self]
  have hT : ∃ T : Module.End ℤ M, (N : Module.End ℤ M) - S = (1 - g) * T := by
    refine ⟨∑ i ∈ Finset.range N, ∑ k ∈ Finset.range i, g ^ k, ?_⟩
    rw [Finset.mul_sum]
    simp_rw [mul_neg_geom_sum]
    rw [Finset.sum_sub_distrib, hS]
    simp
  obtain ⟨T, hT⟩ := hT
  have htf : ∀ (n : ℤ) (x : M), n ≠ 0 → n • x = 0 → x = 0 := by
    intro n x hn h
    apply hj
    rw [map_zero]
    have h1 : (n : ℚ) • j x = 0 := by
      rw [Int.cast_smul_eq_zsmul, ← map_zsmul, h, map_zero]
    exact (smul_eq_zero.mp h1).resolve_left (by exact_mod_cast hn)
  have hA : ∀ x, averaging j g N x = 0 ↔ S x = 0 := by
    intro x
    simp only [averaging, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [← hS]
    constructor
    · intro h
      have hN' : (N : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hN.ne')
      have := (smul_eq_zero.mp h).resolve_left hN'
      exact hj (by rw [this, map_zero])
    · intro h
      rw [h, map_zero, smul_zero]
  let π : M →ₗ[ℤ] C ⧸ Submodule.torsion ℤ C :=
    (Submodule.torsion ℤ C).mkQ ∘ₗ (LinearMap.range (1 - g)).mkQ
  have hπ : Function.Surjective π :=
    (Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective _)
  let φ := (averaging j g N).rangeRestrict
  have hφ : Function.Surjective φ := LinearMap.surjective_rangeRestrict _
  have hker : LinearMap.ker π = LinearMap.ker φ := by
    rw [LinearMap.ker_rangeRestrict]
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hA]
    show (Submodule.Quotient.mk (Submodule.Quotient.mk x : C) : C ⧸ Submodule.torsion ℤ C) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_torsion_iff]
    constructor
    · rintro ⟨a, ha⟩
      rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha
      obtain ⟨y, hy⟩ := ha
      apply htf (a : ℤ) _ (nonZeroDivisors.coe_ne_zero a)
      have : S ((1 - g) y) = 0 := by
        rw [← Module.End.mul_apply, hS1, LinearMap.zero_apply]
      rw [hy, map_zsmul] at this
      exact this
    · intro h
      refine ⟨⟨(N : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hN.ne')⟩, ?_⟩
      rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      refine ⟨T x, ?_⟩
      rw [← Module.End.mul_apply, ← hT, LinearMap.sub_apply, h, sub_zero,
        Module.End.natCast_apply]
      simp
  refine ⟨(π.quotKerEquivOfSurjective hπ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (φ.quotKerEquivOfSurjective hφ)), ?_⟩
  intro x
  have h1 : (π.quotKerEquivOfSurjective hπ).symm
      (Submodule.Quotient.mk (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
    rfl
  rw [LinearEquiv.trans_apply, h1, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl
