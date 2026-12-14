import OMAStatements.S_mo_410679

/- In every universe u, let K = ULift.{u} ℚ_[3] and let f be the power series
associated to (1 + X)^3 - 1 over integers 3 K. The root characterization is
  ∀ (n : ℕ) (x : AlgebraicClosure K),
    x ∈ iterateRoots 3 K f n ↔ (x + 1) ^ (3 ^ n) = 1. -/

open OMA.S_mo_410679 Polynomial Filter Topology
open scoped BigOperators IntermediateField

noncomputable section

universe u

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev K₃ := ULift.{u} ℚ_[3]
private abbrev R₃ := integers 3 K₃.{u}
private abbrev L₃ := AlgebraicClosure K₃.{u}

local instance : FiniteDimensional ℚ_[3] K₃.{u} := by
  let e : K₃.{u} ≃ₐ[ℚ_[3]] ℚ_[3] := ULift.algEquiv
  exact FiniteDimensional.of_injective e.toLinearMap e.injective

local instance : CharZero K₃.{u} :=
  RingHom.charZero (ULift.ringEquiv : K₃.{u} ≃+* ℚ_[3]).toRingHom

local instance : Algebra ℚ_[3] L₃.{u} :=
  Algebra.compHom L₃.{u} (algebraMap ℚ_[3] K₃.{u})

local instance padicClosureTower : IsScalarTower ℚ_[3] K₃.{u} L₃.{u} :=
  IsScalarTower.of_algebraMap_eq' rfl

local instance : Algebra.IsAlgebraic ℚ_[3] L₃.{u} :=
  @Algebra.IsAlgebraic.trans ℚ_[3] K₃.{u} L₃.{u} _ _ _ _ _ _
    padicClosureTower.{u} _ _ _

local instance : Algebra ℤ_[3] K₃.{u} :=
  Algebra.compHom K₃.{u} (algebraMap ℤ_[3] ℚ_[3])

local instance padicIntTower : IsScalarTower ℤ_[3] ℤ_[3] K₃.{u} :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private def liftPadicEquiv : K₃.{u} ≃ₐ[ℤ_[3]] ℚ_[3] :=
  { ULift.ringEquiv with commutes' := fun _ => rfl }

local instance : IsFractionRing ℤ_[3] K₃.{u} :=
  IsFractionRing.of_algEquiv liftPadicEquiv.{u}.symm

private def seriesPoly (n : ℕ) : R₃.{u}[X] :=
  (X + 1) ^ (3 ^ n) - 1

private noncomputable abbrev f : PowerSeries R₃.{u} := (seriesPoly.{u} 1 : R₃.{u}[X])

private theorem eval_seriesPoly (x : L₃.{u}) (n : ℕ) :
    (seriesPoly.{u} n).eval₂ ((algebraMap K₃.{u} L₃.{u}).comp (algebraMap R₃.{u} K₃.{u})) x =
      (x + 1) ^ (3 ^ n) - 1 := by
  simp [seriesPoly, eval₂_pow]

private theorem iterate_eq (n : ℕ) : iterateSeries f.{u} n = (seriesPoly.{u} n : PowerSeries R₃.{u}) := by
  induction n with
  | zero => simp [iterateSeries, seriesPoly]
  | succ n ih =>
    rw [iterateSeries, ih]
    have hs : PowerSeries.HasSubst (seriesPoly.{u} n : PowerSeries R₃.{u}) := by
      apply PowerSeries.HasSubst.of_constantCoeff_zero
      change PowerSeries.constantCoeff (seriesPoly.{u} n : PowerSeries R₃.{u}) = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero]
      simp [seriesPoly]
    rw [PowerSeries.subst_coe hs]
    simp only [seriesPoly, map_sub, map_pow, map_add, Polynomial.aeval_X, map_one,
      Polynomial.coe_sub, Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_one,
      Polynomial.coe_X, sub_add_cancel, ← pow_mul]
    rw [pow_succ (3 : ℕ) n, pow_one]

local instance : NormedField L₃.{u} := spectralNorm.normedField ℚ_[3] L₃.{u}
local instance : IsUltrametricDist L₃.{u} :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
    (isNonarchimedean_spectralNorm (K := ℚ_[3]) (L := L₃.{u}))

private theorem norm_three : ‖(3 : L₃.{u})‖ = (3 : ℝ)⁻¹ := by
  have h := spectralNorm_extends (K := ℚ_[3]) (L := L₃.{u}) (3 : ℚ_[3])
  change ‖algebraMap ℚ_[3] L₃.{u} 3‖ = _ at h
  rw [map_ofNat] at h
  exact h.trans (Padic.norm_p (p := 3))

private theorem norm_cubic (x : L₃.{u}) (hx : 1 ≤ ‖x‖) :
    ‖(x + 1)^3 - 1‖ = ‖x‖ ^ 3 := by
  have hmax : ‖x + 1‖ ≤ ‖x‖ := by
    simpa [max_eq_left hx] using IsUltrametricDist.norm_add_le_max x (1 : L₃.{u})
  have hpos : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have hsmall : ‖3 * x * (x + 1)‖ < ‖x^3‖ := by
    rw [norm_mul, norm_mul, norm_three, norm_pow]
    calc
      (3 : ℝ)⁻¹ * ‖x‖ * ‖x + 1‖ ≤ (3 : ℝ)⁻¹ * ‖x‖ * ‖x‖ := by gcongr
      _ < 1 * ‖x‖ * ‖x‖ := by
        gcongr
        norm_num
      _ ≤ ‖x‖ ^ 3 := by
        rw [one_mul, pow_succ, pow_two]
        nlinarith [mul_nonneg (mul_nonneg hpos.le hpos.le) (sub_nonneg.mpr hx)]
  rw [show (x + 1)^3 - 1 = x^3 + 3*x*(x+1) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsmall.ne.symm,
    max_eq_left hsmall.le, norm_pow]

private theorem norm_lt_one_of_root (n : ℕ) (x : L₃.{u}) (hx : (x + 1)^(3^n) = 1) :
    ‖x‖ < 1 := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ n ih =>
    have hy : (((x + 1)^3 - 1) + 1) ^ (3^n) = 1 := by
      simpa only [sub_add_cancel, ← pow_mul, ← pow_succ'] using hx
    by_contra! h
    have := ih _ hy
    rw [norm_cubic x h] at this
    exact (not_lt_of_ge (one_le_pow₀ h)) this

private theorem mem_iterateRoots_iff (n : ℕ) (x : L₃.{u}) :
    x ∈ iterateRoots 3 K₃.{u} f.{u} n ↔ (x + 1) ^ (3 ^ n) = 1 := by
  have he : ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ Finset.range N, algebraMap K₃.{u} L₃.{u}
        ((PowerSeries.coeff i (iterateSeries f.{u} n) : R₃.{u}) : K₃.{u}) * x ^ i) =
      (x + 1) ^ (3 ^ n) - 1 := by
    filter_upwards [eventually_ge_atTop ((seriesPoly.{u} n).natDegree + 1)] with N hN
    rw [← eval_seriesPoly, eval₂_eq_sum_range' _ hN x, iterate_eq.{u}]
    simp [Polynomial.coeff_coe]
  have hn : ∀ᶠ N : ℕ in atTop,
      spectralNorm ℚ_[3] L₃.{u}
        (∑ i ∈ Finset.range N, algebraMap K₃.{u} L₃.{u}
          ((PowerSeries.coeff i (iterateSeries f.{u} n) : R₃.{u}) : K₃.{u}) * x ^ i) =
      ‖(x + 1) ^ (3 ^ n) - 1‖ := by
    filter_upwards [he] with N hN
    rw [hN]
    rfl
  change ‖x‖ < 1 ∧ Tendsto _ atTop (𝓝 0) ↔ _
  rw [tendsto_congr' hn, tendsto_const_nhds_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨And.right, fun h => ⟨norm_lt_one_of_root n x h, h⟩⟩

private theorem span_three_maximal : (Ideal.span ({3} : Set ℤ_[3])).IsMaximal := by
  change (Ideal.span ({((3 : ℕ) : ℤ_[3])} : Set ℤ_[3])).IsMaximal
  rw [← PadicInt.maximalIdeal_eq_span_p (p := 3)]
  infer_instance

private theorem three_notMem_sq : (3 : ℤ_[3]) ∉ (Ideal.span ({3} : Set ℤ_[3])) ^ 2 := by
  change ((3 : ℕ) : ℤ_[3]) ∉ (Ideal.span ({((3 : ℕ) : ℤ_[3])} : Set ℤ_[3])) ^ 2
  rw [Ideal.span_singleton_pow, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_p (p := 3)]
  norm_num

private theorem irreducible_of_eisenstein_three {P : ℤ_[3][X]} (hm : P.Monic)
    (hd : 0 < P.natDegree)
    (hc : ∀ i < P.natDegree, P.coeff i ∈ Ideal.span ({3} : Set ℤ_[3]))
    (h0 : P.coeff 0 ∉ (Ideal.span ({3} : Set ℤ_[3])) ^ 2) :
    Irreducible (P.map (algebraMap ℤ_[3] ℚ_[3])) := by
  apply (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[3])).mp
  exact (hm.isEisensteinAt_of_mem_of_notMem span_three_maximal.ne_top
    (fun {i} hi => hc i hi) h0).irreducible span_three_maximal.isPrime hm.isPrimitive hd

private theorem base_cubic_irreducible : Irreducible (X ^ 3 - C (3 : ℚ_[3])) := by
  have hm : (X ^ 3 - C (3 : ℤ_[3])).Monic := monic_X_pow_sub_C _ (by decide)
  have hd : (X ^ 3 - C (3 : ℤ_[3])).natDegree = 3 := by simp
  have h := irreducible_of_eisenstein_three hm (by rw [hd]; decide)
    (fun i hi => by
      rw [hd] at hi
      interval_cases i <;> simp [coeff_X_pow])
    (by simpa [coeff_X_pow] using three_notMem_sq)
  have hmap : (X ^ 3 - C (3 : ℤ_[3])).map (algebraMap ℤ_[3] ℚ_[3]) =
      X ^ 3 - C (3 : ℚ_[3]) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun t : ℚ_[3] => X ^ 3 - C t) (map_ofNat (algebraMap ℤ_[3] ℚ_[3]) 3)
  rwa [hmap] at h

private theorem base_cyclotomic_irreducible (n : ℕ) :
    Irreducible (cyclotomic (3 ^ n) ℚ_[3]) := by
  cases n with
  | zero => simpa only [pow_zero, cyclotomic_one, C_1] using (irreducible_X_sub_C (1 : ℚ_[3]))
  | succ n =>
    let P : ℤ[X] := (cyclotomic (3 ^ (n + 1)) ℤ).comp (X + 1)
    let P' : ℤ_[3][X] := P.map (Int.castRingHom _)
    have he : P.IsEisensteinAt (Ideal.span ({3} : Set ℤ)) :=
      cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt 3 n
    have hm : P.Monic := by
      change ((cyclotomic _ ℤ).comp (X + 1)).Monic
      rw [← C_1]
      exact (cyclotomic.monic _ ℤ).comp (monic_X_add_C 1) (by rw [natDegree_X_add_C]; decide)
    have hd : 0 < P.natDegree := by
      dsimp [P]
      rw [natDegree_comp, ← C_1, natDegree_X_add_C, mul_one, natDegree_cyclotomic]
      exact Nat.totient_pos.mpr (pow_pos (by decide) _)
    have h0 : P.coeff 0 = 3 := by
      dsimp [P]
      rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_one, zero_add,
        cyclotomic_prime_pow_eq_geom_sum (by decide : Nat.Prime 3)]
      simp [eval_finsetSum]
    have hp : Irreducible (P'.map (algebraMap ℤ_[3] ℚ_[3])) := by
      apply irreducible_of_eisenstein_three (hm.map _)
      · simpa [P', hm.natDegree_map] using hd
      · intro i hi
        rw [show P'.natDegree = P.natDegree from hm.natDegree_map _] at hi
        obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (he.mem hi)
        rw [show P'.coeff i = (Int.castRingHom ℤ_[3]) (P.coeff i) from coeff_map _ _,
          ha, map_mul, Ideal.mem_span_singleton]
        exact dvd_mul_right _ _
      · simpa [P', coeff_map, h0] using three_notMem_sq
    apply (MulEquiv.irreducible_iff (taylorEquiv (1 : ℚ_[3])).toRingEquiv.toMulEquiv).mp
    change Irreducible (taylor 1 (cyclotomic (3 ^ (n + 1)) ℚ_[3]))
    simpa [P', P, taylor_apply, map_comp, map_cyclotomic] using hp

private theorem cubic_irreducible : Irreducible (X ^ 3 - C (3 : K₃.{u})) := by
  let e : ℚ_[3] ≃+* K₃.{u} := ULift.ringEquiv.symm
  have h := base_cubic_irreducible.map (Polynomial.mapEquiv e).toMulEquiv
  change Irreducible ((X ^ 3 - C (3 : ℚ_[3])).map e.toRingHom) at h
  rwa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_ofNat] at h

private theorem cyclotomic_three_pow_irreducible (n : ℕ) :
    Irreducible (cyclotomic (3 ^ n) K₃.{u}) := by
  let e : ℚ_[3] ≃+* K₃.{u} := ULift.ringEquiv.symm
  have h := (base_cyclotomic_irreducible n).map (Polynomial.mapEquiv e).toMulEquiv
  change Irreducible ((cyclotomic (3 ^ n) ℚ_[3]).map e.toRingHom) at h
  rwa [Polynomial.map_cyclotomic] at h

private def padicIntEquiv : ℤ_[3] ≃+* R₃.{u} := by
  change ℤ_[3] ≃+* ↥(integralClosure ℤ_[3] K₃.{u})
  exact (@IsIntegralClosure.equiv ℤ_[3] ℤ_[3] K₃.{u} _ _ _ _ _ _
    (integralClosure ℤ_[3] K₃.{u}) _ _ _ _ _ padicIntTower.{u} _).toRingEquiv

private theorem uniformizer_ne_zero : (3 : R₃.{u}) ≠ 0 := by
  intro h
  have : (3 : ℤ_[3]) = 0 := padicIntEquiv.{u}.injective (by
    rw [map_ofNat, map_zero]
    exact h)
  have hn := PadicInt.norm_p (p := 3)
  rw [show (↑(3 : ℕ) : ℤ_[3]) = 3 from rfl, this, norm_zero] at hn
  norm_num at hn

private theorem uniformizer_maximal : (Ideal.span ({3} : Set R₃.{u})).IsMaximal := by
  have h := (Ideal.isMaximal_map_iff_of_bijective padicIntEquiv.toRingHom
    padicIntEquiv.bijective).2 span_three_maximal
  simpa only [Ideal.map_span, RingEquiv.coe_toRingHom, Set.image_singleton, map_ofNat] using h

private def quotientEquiv (n : ℕ) :
    (R₃.{u} ⧸ Ideal.span ({(3 : R₃.{u}) ^ n} : Set R₃.{u})) ≃+* ZMod (3 ^ n) := by
  let I : Ideal ℤ_[3] := Ideal.span {(3 : ℤ_[3]) ^ n}
  let J : Ideal R₃.{u} := Ideal.span {(3 : R₃.{u}) ^ n}
  have hIJ : J = I.map padicIntEquiv.toRingHom := by
    simp only [I, J, Ideal.map_span, Set.image_singleton, map_pow, map_ofNat]
  exact (Ideal.quotientEquiv I J padicIntEquiv.{u} hIJ).symm.trans <|
    (Ideal.quotEquivOfEq (PadicInt.ker_toZModPow (p := 3) n).symm).trans <|
      RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZModPow n))

private theorem absolute_not_commutative :
    ¬ IsMulCommutative Gal(L₃.{u}/K₃.{u}) := by
  intro h
  let : IsAbelianGalois K₃.{u} L₃.{u} :=
    { toIsGalois := inferInstance, toIsMulCommutative := h }
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (3 : L₃.{u}) (by decide : 0 < 3)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot L₃.{u} 3
  let E := K₃.{u}⟮a⟯
  have haE : a ∈ E := IntermediateField.mem_adjoin_simple_self K₃.{u} a
  let P : K₃.{u}[X] := X ^ 3 - C 3
  have hm (x : L₃.{u}) (hx : x ^ 3 = 3) : minpoly K₃.{u} x = P :=
    (minpoly.eq_of_irreducible_of_monic cubic_irreducible
      (by simp [hx, map_ofNat]) (monic_X_pow_sub_C _ (by decide))).symm
  have ha0 : a ≠ 0 := by
    intro he
    simp [he] at ha
  have hzetaA : (ζ * a) ^ 3 = 3 := by rw [mul_pow, hζ.pow_eq_one, one_mul, ha]
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit
    (F := K₃.{u}) (E := L₃.{u}) (x := ζ * a) (y := a)).mp ((hm _ hzetaA).trans (hm _ ha).symm)
  have hζaE : ζ * a ∈ E := by
    have hmem := (σ.restrictNormal E ⟨a, haE⟩).property
    rw [AlgEquiv.restrictNormal_apply] at hmem
    change σ a = ζ * a at hσ
    rwa [hσ] at hmem
  have hζE : ζ ∈ E := by
    have hm' := mul_mem hζaE (inv_mem haE)
    simpa [mul_assoc, mul_inv_cancel₀ ha0] using hm'
  have hle : K₃.{u}⟮ζ⟯ ≤ E := IntermediateField.adjoin_simple_le_iff.mpr hζE
  have hdiv := IntermediateField.finrank_dvd_of_le_right hle
  have hE : Module.finrank K₃.{u} E = 3 := by
    change Module.finrank K₃.{u} K₃.{u}⟮a⟯ = _
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a), hm a ha]
    simp [P]
  have hi : Irreducible (cyclotomic 3 K₃.{u}) := by
    simpa only [pow_one] using cyclotomic_three_pow_irreducible.{u} 1
  have hZ : Module.finrank K₃.{u} K₃.{u}⟮ζ⟯ = 2 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ),
      ← hζ.minpoly_eq_cyclotomic_of_irreducible hi,
      natDegree_cyclotomic]
    decide
  rw [hE, hZ] at hdiv
  norm_num at hdiv

private theorem adjoin_shifted (F : Type*) {E : Type*}
    [Field F] [Field E] [Algebra F E] (s : Set E) :
    IntermediateField.adjoin F {x : E | x + 1 ∈ s} = IntermediateField.adjoin F s := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    change x + 1 ∈ s at hx
    have hx' : x + 1 ∈ IntermediateField.adjoin F s :=
      IntermediateField.subset_adjoin F s hx
    change x ∈ IntermediateField.adjoin F s
    simpa only [add_sub_cancel_right] using
      sub_mem hx' (one_mem (IntermediateField.adjoin F s))
  · apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    have hy : x - 1 ∈ {x : E | x + 1 ∈ s} := by
      change (x - 1) + 1 ∈ s
      rwa [sub_add_cancel]
    have hy' : x - 1 ∈ IntermediateField.adjoin F {x : E | x + 1 ∈ s} :=
      IntermediateField.subset_adjoin F _ hy
    change x ∈ IntermediateField.adjoin F {x : E | x + 1 ∈ s}
    simpa only [sub_add_cancel] using
      add_mem hy' (one_mem (IntermediateField.adjoin F {x : E | x + 1 ∈ s}))

private theorem cyclotomic_adjoin (S : Set ℕ) :
    IsCyclotomicExtension S K₃.{u} (IntermediateField.adjoin K₃.{u}
      {x : L₃.{u} | ∃ m ∈ S, m ≠ 0 ∧ (x + 1) ^ m = 1}) := by
  rw [show {x : L₃.{u} | ∃ m ∈ S, m ≠ 0 ∧ (x + 1) ^ m = 1} =
    {x : L₃.{u} | x + 1 ∈ {y : L₃.{u} | ∃ m ∈ S, m ≠ 0 ∧ y ^ m = 1}} from rfl, adjoin_shifted K₃.{u}]
  apply IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
  intro m hm hn
  have : NeZero m := ⟨hn⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot L₃.{u} m

private abbrev level (n : ℕ) := IntermediateField.adjoin K₃.{u} (iterateRoots 3 K₃.{u} f.{u} n)

private theorem level_cyclotomic (n : ℕ) : IsCyclotomicExtension {3 ^ n} K₃.{u} (level.{u} n) := by
  have hs : iterateRoots 3 K₃.{u} f.{u} n = {x : L₃.{u} | ∃ m ∈ ({3 ^ n} : Set ℕ),
      m ≠ 0 ∧ (x + 1) ^ m = 1} := by
    ext x
    simp [mem_iterateRoots_iff]
  unfold level
  rw [hs]
  exact cyclotomic_adjoin _

private abbrev total := IntermediateField.adjoin K₃.{u} (⋃ n : ℕ, iterateRoots 3 K₃.{u} f.{u} n)

private theorem total_cyclotomic :
    IsCyclotomicExtension (Set.range fun n : ℕ => 3 ^ n) K₃.{u} total.{u} := by
  have hs : (⋃ n : ℕ, iterateRoots 3 K₃.{u} f.{u} n) =
      {x : L₃.{u} | ∃ m ∈ Set.range (fun n : ℕ => 3 ^ n), m ≠ 0 ∧ (x + 1) ^ m = 1} := by
    ext x
    simp only [Set.mem_iUnion, mem_iterateRoots_iff.{u}, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨3 ^ n, ⟨n, rfl⟩, pow_ne_zero _ (by decide), hn⟩
    · rintro ⟨_, ⟨n, rfl⟩, _, hn⟩
      exact ⟨n, hn⟩
  unfold total
  rw [hs]
  exact cyclotomic_adjoin _

private theorem f_coeffs : PowerSeries.constantCoeff f.{u} = 0 ∧
    PowerSeries.coeff 1 f.{u} = 3 ∧ PowerSeries.coeff 3 f.{u} = 1 := by
  have he : seriesPoly.{u} 1 = X ^ 3 + C (3 : R₃.{u}) * X ^ 2 + C (3 : R₃.{u}) * X := by
    simp only [seriesPoly, pow_one, show C (3 : R₃.{u}) = 3 from map_ofNat _ _]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change PowerSeries.constantCoeff (seriesPoly.{u} 1 : PowerSeries R₃.{u}) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero]
    simp only [seriesPoly, eval_sub, eval_pow, eval_add, eval_X, eval_one, zero_add, one_pow, sub_self]
  · change PowerSeries.coeff 1 (seriesPoly.{u} 1 : PowerSeries R₃.{u}) = 3
    rw [Polynomial.coeff_coe, he]
    norm_num [coeff_X_pow, coeff_C_mul]
  · change PowerSeries.coeff 3 (seriesPoly.{u} 1 : PowerSeries R₃.{u}) = 1
    rw [Polynomial.coeff_coe, he]
    norm_num [coeff_X_pow, coeff_C_mul]

private theorem level_galois (n : ℕ) : IsGalois K₃.{u} (level.{u} n) := by
  let := level_cyclotomic n
  exact IsCyclotomicExtension.isGalois {3 ^ n} K₃.{u} (level.{u} n)

private theorem level_equiv (n : ℕ) :
    Nonempty (Gal((level.{u} n)/K₃.{u}) ≃* (R₃.{u} ⧸ Ideal.span ({(3 : R₃.{u}) ^ n} : Set R₃.{u}))ˣ) := by
  let := level_cyclotomic n
  exact ⟨(IsCyclotomicExtension.autEquivPow (level.{u} n)
    (cyclotomic_three_pow_irreducible n)).trans (Units.mapEquiv (quotientEquiv n).symm.toMulEquiv)⟩

private theorem f_linear_nonunit : ¬ IsUnit (PowerSeries.coeff 1 f.{u}) := by
  rw [f_coeffs.2.1]
  intro h
  exact uniformizer_maximal.ne_top (Ideal.span_singleton_eq_top.mpr h)

open scoped IsMulCommutative

private theorem noIso : ¬ Nonempty (Field.absoluteGaloisGroup K₃.{u} ≃* Gal((total.{u})/K₃.{u})) := by
  rintro ⟨e⟩
  let := total_cyclotomic.{u}
  let := IsCyclotomicExtension.isAbelianGalois (Set.range fun n : ℕ => 3 ^ n) K₃.{u} total.{u}
  apply absolute_not_commutative.{u}
  exact ⟨⟨fun a b => e.injective
    ((e.map_mul a b).trans ((mul_comm (e a) (e b)).trans (e.map_mul b a).symm))⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410679.main) := by
  intro h
  exact noIso (h 3 (ULift ℚ_[3]) 3 uniformizer_ne_zero uniformizer_maximal f f_coeffs.1
    f_linear_nonunit ⟨3, by rw [f_coeffs.2.2]; exact isUnit_one⟩ level_galois level_equiv)

end
