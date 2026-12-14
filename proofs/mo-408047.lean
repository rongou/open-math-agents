import OMAStatements.S_mo_408047

-- Crux: with the standard p-adic topology on Padic 3, there exists a
-- multiplicative homomorphism c : (Padic 3)ˣ →* ℂˣ such that
-- (∀ s : Set ℂˣ, IsOpen (c ⁻¹' s)) and c (-1) = -1.

open OMA.S_mo_408047 Matrix
open scoped Topology

private local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem threeNeZero : (3 : Padic 3) ≠ 0 := by norm_num

private theorem normalized_norm (x : (Padic 3)ˣ) :
    ‖(x : Padic 3) * (3 : Padic 3) ^ (-(x : Padic 3).valuation)‖ = 1 := by
  have hx := Units.ne_zero x
  have hz : ((x : Padic 3) * (3 : Padic 3) ^ (-(x : Padic 3).valuation)) ≠ 0 :=
    mul_ne_zero hx (zpow_ne_zero _ threeNeZero)
  rw [Padic.norm_eq_zpow_neg_valuation hz, Padic.valuation_mul hx (zpow_ne_zero _ threeNeZero),
    Padic.valuation_zpow]
  have hthree : Padic.valuation (3 : Padic 3) = 1 := Padic.valuation_p
  rw [hthree, mul_one, add_neg_cancel, neg_zero, zpow_zero]

private noncomputable def padicUnit : (Padic 3)ˣ →* (PadicInt 3)ˣ where
  toFun x := PadicInt.mkUnits (normalized_norm x)
  map_one' := by
    apply Units.ext
    apply Subtype.ext
    change (1 : Padic 3) * (3 : Padic 3) ^ (-Padic.valuation 1) = 1
    rw [Padic.valuation_one, neg_zero, zpow_zero, mul_one]
  map_mul' x y := by
    apply Units.ext
    apply Subtype.ext
    change ((x : Padic 3) * y) * (3 : Padic 3) ^ (-((x : Padic 3) * y).valuation) =
      ((x : Padic 3) * (3 : Padic 3) ^ (-(x : Padic 3).valuation)) *
        ((y : Padic 3) * (3 : Padic 3) ^ (-(y : Padic 3).valuation))
    rw [Padic.valuation_mul x.ne_zero y.ne_zero, neg_add, zpow_add₀ threeNeZero]
    ac_rfl

private theorem padicUnit_of_norm_one (x : (Padic 3)ˣ) (hx : ‖(x : Padic 3)‖ = 1) :
    (((padicUnit x : (PadicInt 3)ˣ) : PadicInt 3) : Padic 3) = x := by
  change (x : Padic 3) * (3 : Padic 3) ^ (-(x : Padic 3).valuation) = x
  rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero] at hx
  rw [(zpow_eq_one_iff_right₀ (by norm_num : 0 ≤ (3 : ℝ))
    (by norm_num : (3 : ℝ) ≠ 1)).mp hx, zpow_zero, mul_one]

private noncomputable def residueSign : (ZMod 3)ˣ →* ℂˣ :=
  Units.map ((Int.castRingHom ℂ).toMonoidHom.comp (quadraticChar (ZMod 3)).toMonoidHom)

private noncomputable def padicResidue : (Padic 3)ˣ →* (ZMod 3)ˣ :=
  (Units.map (PadicInt.toZMod (p := 3)).toMonoidHom).comp padicUnit

private theorem padicResidue_of_close (x : (Padic 3)ˣ)
    (hx : ‖(x : Padic 3) - 1‖ < 1) : padicResidue x = 1 := by
  have hnorm : ‖(x : Padic 3)‖ = 1 :=
    (Padic.norm_eq_of_norm_sub_lt_right (by simpa only [norm_one] using hx)).trans norm_one
  let u : PadicInt 3 := padicUnit x
  have hu : PadicInt.toZMod (u - 1) = 0 := by
    have hker : u - 1 ∈ RingHom.ker (PadicInt.toZMod (p := 3)) := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
        ← PadicInt.norm_lt_one_iff_dvd]
      change ‖(u : Padic 3) - 1‖ < 1
      rwa [padicUnit_of_norm_one x hnorm]
    exact RingHom.mem_ker.mp hker
  apply Units.ext
  change PadicInt.toZMod u = 1
  simpa only [map_sub, map_one, sub_eq_zero] using hu

private theorem padicResidue_neg_one : padicResidue (-1) = -1 := by
  apply Units.ext
  change PadicInt.toZMod (p := 3) (↑(padicUnit (-1))) = -1
  have hu : ((padicUnit (-1) : (PadicInt 3)ˣ) : PadicInt 3) = -1 := by
    apply Subtype.ext
    simpa only [Units.val_neg, Units.val_one, PadicInt.coe_neg, PadicInt.coe_one] using
      padicUnit_of_norm_one (-1) (by simp)
  rw [hu, map_neg, map_one]

private theorem residueSign_neg_one : residueSign (-1) = -1 := by
  apply Units.ext
  change ((quadraticChar (ZMod 3) (-1) : ℤ) : ℂ) = -1
  have h : quadraticChar (ZMod 3) (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    decide
  rw [h, Int.cast_neg, Int.cast_one]

private theorem existsOddCharacter :
    ∃ c : Character (Padic 3), c.val (-1) = -1 := by
  refine ⟨⟨residueSign.comp padicResidue, ?_⟩, ?_⟩
  · suffices IsLocallyConstant (⇑padicResidue) from this.comp residueSign
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro x
    let U : Set (Padic 3)ˣ := {y | ‖((y * x⁻¹ : (Padic 3)ˣ) : Padic 3) - 1‖ < 1}
    refine ⟨U, ?_, ?_, ?_⟩
    · exact isOpen_lt ((Units.continuous_val.mul continuous_const).sub continuous_const).norm
        continuous_const
    · simp [U]
    · intro y hy
      have he : padicResidue (y * x⁻¹) = 1 := padicResidue_of_close _ hy
      rw [map_mul, map_inv, mul_inv_eq_one] at he
      exact he
  · change residueSign (padicResidue (-1)) = -1
    rw [padicResidue_neg_one, residueSign_neg_one]

section
variable {F : Type*} [Field F] {n : ℕ}

private def centralBorel (F : Type*) [Field F] (n : ℕ) : borel F n :=
  ⟨⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩, Matrix.BlockTriangular.neg
    Matrix.blockTriangular_one⟩

private theorem centralBorel_comm (x : Sp F n) :
    x * (centralBorel F n).val = (centralBorel F n).val * x := by
  apply Subtype.ext
  change x.val * (-1) = (-1) * x.val
  simp

private theorem torusEntry_central (i : Fin n) :
    torusEntry (centralBorel F n) i = -1 := by
  apply Units.ext
  change (-(1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) F)) (Sum.inl i) (Sum.inl i) = -1
  simp

end

section
variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F] {n : ℕ}

private theorem haarAbs_neg_one : haarAbs (-1 : Fˣ) = 1 := by
  let h : Fˣ →* NNReal := MeasureTheory.distribHaarChar F
  have hsq : h (-1) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, map_one]
  change (h (-1) : ℝ) = 1
  rw [(pow_eq_one_iff_of_nonneg (zero_le : 0 ≤ h (-1)) (by decide : (2 : ℕ) ≠ 0)).mp hsq]
  rfl

private theorem inducingFactor_central (χ : Fin n → Character F) :
    inducingFactor χ (centralBorel F n) = ∏ i, ((χ i).val (-1) : ℂ) := by
  simp [inducingFactor, torusEntry_central, haarAbs_neg_one]

private theorem central_action (χ : Fin n → Character F) (f : inducedSpace χ) :
    principalSeries χ (centralBorel F n).val f =
      inducingFactor χ (centralBorel F n) • f := by
  apply Subtype.ext
  funext x
  change f.val (x * (centralBorel F n).val) = inducingFactor χ (centralBorel F n) * f.val x
  rw [centralBorel_comm]
  exact f.property.1 (centralBorel F n) x

private theorem intertwiner_eq_zero {χ χ' : Fin n → Character F}
    (h : inducingFactor χ (centralBorel F n) ≠ inducingFactor χ' (centralBorel F n))
    (T : (principalSeries χ).IntertwiningMap (principalSeries χ')) : T = 0 := by
  apply DFunLike.ext
  intro f
  have he := Representation.IntertwiningMap.isIntertwining _ _ T (centralBorel F n).val f
  simp only [central_action, map_smul] at he
  change T f = 0
  refine (smul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr h)
  rw [sub_smul, sub_eq_zero.mpr he]

end

private theorem counterexample {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
    (h : ∀ χ χ' : Fin 3 → Character F,
      (∃ T : (principalSeries χ).IntertwiningMap (principalSeries χ'), T ≠ 0) ↔
        characterSet χ = characterSet χ')
    (hex : ∃ a : Character F, a.val (-1) = -1) : False := by
  obtain ⟨a, ha⟩ := hex
  let b : Character F := ⟨1, IsLocallyConstant.const 1⟩
  let χ : Fin 3 → Character F := ![a, a, b]
  let χ' : Fin 3 → Character F := ![a, b, b]
  have hset : characterSet χ = characterSet χ' := by
    ext c
    simp [characterSet, Set.mem_range, Fin.exists_fin_succ, χ, χ']
  have hscalar : inducingFactor χ (centralBorel F 3) ≠
      inducingFactor χ' (centralBorel F 3) := by
    rw [inducingFactor_central, inducingFactor_central, Fin.prod_univ_three, Fin.prod_univ_three]
    simp [χ, χ', b, ha]
    norm_num
  obtain ⟨T, hT⟩ := (h χ χ').mpr hset
  exact hT (intertwiner_eq_zero hscalar T)

universe u

private noncomputable local instance liftedNormedField :
    NontriviallyNormedField (ULift.{u} (Padic 3)) where
  toNormedField := NormedField.induced _ _ ULift.ringEquiv ULift.down_injective
  non_trivial := by
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm (Padic 3)
    exact ⟨ULift.up x, hx⟩

private theorem downIsometry : Isometry (ULift.down : ULift.{u} (Padic 3) → Padic 3) :=
  fun _ _ => rfl

private local instance liftedUltrametric : IsUltrametricDist (ULift.{u} (Padic 3)) :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max x.down y.down z.down⟩

private local instance liftedLocallyCompact : LocallyCompactSpace (ULift.{u} (Padic 3)) :=
  (Equiv.ulift.toHomeomorphOfIsInducing downIsometry.isUniformInducing.isInducing).locallyCompactSpace_iff.mpr
    inferInstance

private local instance liftedCharZero : CharZero (ULift.{u} (Padic 3)) where
  cast_injective := by
    intro m n h
    exact Nat.cast_injective (R := Padic 3) (congrArg ULift.down h)

private theorem existsLiftedOddCharacter :
    ∃ c : Character (ULift.{u} (Padic 3)), c.val (-1) = -1 := by
  obtain ⟨a, ha⟩ := existsOddCharacter
  let d : (ULift.{u} (Padic 3))ˣ →* (Padic 3)ˣ := Units.map ULift.ringEquiv.toMonoidHom
  have hd : Continuous d := Units.continuous_iff.mpr
    ⟨downIsometry.continuous.comp Units.continuous_val,
      downIsometry.continuous.comp Units.continuous_coe_inv⟩
  exact ⟨⟨a.val.comp d, a.property.comp_continuous hd⟩, ha⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408047.main) := by
  intro h
  exact @counterexample (ULift (Padic 3)) liftedNormedField liftedLocallyCompact
    (@h (ULift (Padic 3)) liftedNormedField liftedUltrametric liftedLocallyCompact liftedCharZero 3)
    existsLiftedOddCharacter
