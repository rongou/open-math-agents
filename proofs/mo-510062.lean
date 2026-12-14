import OMAStatements.S_mo_510062

open MvPolynomial OMA.S_mo_510062

theorem OMA.solution : type_of% @OMA.S_mo_510062.main := by
  intro K _ n v s hs _ _ W _ I
  have hcomp : (rescale W).comp (rescale fun i => (W i)⁻¹) =
      AlgHom.id K (MvPolynomial (Fin n) K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rescale, aeval_X, map_mul, algHom_C,
      MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, Units.inv_mul, map_one, one_mul]
  have hrescale : Function.Surjective (rescale W) := fun p =>
    ⟨rescale (fun i => (W i)⁻¹) p, DFunLike.congr_fun hcomp p⟩
  let J := I.map (rescale W).toRingHom
  let includeCoeffs := MvPolynomial.map (σ := Fin n) v.valuationSubring.subtype
  let reduceCoeffs := MvPolynomial.map (σ := Fin n) (IsLocalRing.residue v.valuationSubring)
  let L := (J.comap includeCoeffs).map reduceCoeffs
  have hreduce : Function.Surjective reduceCoeffs :=
    MvPolynomial.map_surjective _ IsLocalRing.residue_surjective
  have hforms : initialForms v s W I = (L : Set _) := by
    apply Set.ext
    intro p
    change (p = 0 ∨ _) ↔ p ∈ L
    constructor
    · rintro (rfl | ⟨f, hf, c, F, _, hF, _, rfl⟩)
      · exact L.zero_mem
      · apply Ideal.mem_map_of_mem reduceCoeffs (x := F)
        change MvPolynomial.map v.valuationSubring.subtype F ∈ J
        rw [hF]
        exact J.mul_mem_left _ (Ideal.mem_map_of_mem (rescale W).toRingHom hf)
    · intro hpL
      by_cases hp : p = 0
      · exact Or.inl hp
      obtain ⟨F, hF, hFp⟩ := (Ideal.mem_map_iff_of_surjective reduceCoeffs hreduce).mp hpL
      have hFJ : includeCoeffs F ∈ J := hF
      obtain ⟨f, hf, hff⟩ :=
        (Ideal.mem_map_iff_of_surjective (rescale W).toRingHom hrescale).mp hFJ
      have hunit : ∃ m, v ((coeff m F : v.valuationSubring) : K) = 1 := by
        by_contra! hn
        apply hp
        rw [← hFp]
        apply MvPolynomial.ext
        intro m
        change coeff m (MvPolynomial.map (IsLocalRing.residue _) F) = coeff m 0
        rw [coeff_map, coeff_zero, IsLocalRing.residue_eq_zero_iff, v.mem_maximalIdeal_iff]
        exact lt_of_le_of_ne (coeff m F).property (hn m)
      refine Or.inr ⟨f, hf, 1, F, ?_, ?_, hunit, hFp⟩
      · rw [map_one, hs]
      · rw [map_one, one_mul]
        exact hff.symm
  rw [hforms, Ideal.span_eq]
