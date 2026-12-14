import OMAStatements.S_mo_289296

theorem OMA.solution : type_of% @OMA.S_mo_289296.main := by
  constructor
  · intro R H M _ _ _ _ _ _
    refine ⟨{
      smul := fun h m => HopfAlgebra.antipode R (MulOpposite.unop h) • m
      one_smul := fun m => by
        show HopfAlgebra.antipode R (1 : H) • m = m
        rw [HopfAlgebra.antipode_one, one_smul]
      mul_smul := fun x y m => by
        show HopfAlgebra.antipode R (MulOpposite.unop (x * y)) • m =
          HopfAlgebra.antipode R (MulOpposite.unop x) •
            (HopfAlgebra.antipode R (MulOpposite.unop y) • m)
        rw [MulOpposite.unop_mul, HopfAlgebra.antipode_mul_antidistrib, mul_smul]
      smul_zero := fun x => smul_zero _
      smul_add := fun x m n => smul_add _ m n
      add_smul := fun x y m => by
        show HopfAlgebra.antipode R (MulOpposite.unop (x + y)) • m =
          HopfAlgebra.antipode R (MulOpposite.unop x) • m +
            HopfAlgebra.antipode R (MulOpposite.unop y) • m
        rw [MulOpposite.unop_add, map_add, add_smul]
      zero_smul := fun m => by
        show HopfAlgebra.antipode R (0 : H) • m = 0
        rw [map_zero, zero_smul]
    }, fun _ _ => rfl⟩
  · refine ⟨MonoidAlgebra ℚ (Multiplicative ℕ), inferInstance, inferInstance, ?_⟩
    rintro ⟨h, hh⟩
    let x : MonoidAlgebra ℚ (Multiplicative ℕ) := MonoidAlgebra.single (Multiplicative.ofAdd 1) 1
    have hmul := @HopfAlgebra.mul_antipode_rTensor_comul_apply ℚ
      (MonoidAlgebra ℚ (Multiplicative ℕ)) _ _ h x
    have hcomul : @CoalgebraStruct.comul ℚ (MonoidAlgebra ℚ (Multiplicative ℕ)) _ _ _
        h.toBialgebra.toCoalgebraStruct x =
        @TensorProduct.tmul ℚ _ (MonoidAlgebra ℚ (Multiplicative ℕ))
          (MonoidAlgebra ℚ (Multiplicative ℕ)) _ _
          (@Algebra.toModule ℚ _ _ _ h.toBialgebra.toAlgebra)
          (@Algebra.toModule ℚ _ _ _ h.toBialgebra.toAlgebra) x x := by
      rw [hh]
      simp [x]
    have hcounit : @CoalgebraStruct.counit ℚ (MonoidAlgebra ℚ (Multiplicative ℕ)) _ _ _
        h.toBialgebra.toCoalgebraStruct x = 1 := by
      rw [hh]
      simp [x]
    rw [hcomul, hcounit] at hmul
    simp only [LinearMap.rTensor_tmul, LinearMap.mul'_apply, map_one] at hmul
    let ev : MonoidAlgebra ℚ (Multiplicative ℕ) →ₐ[ℚ] ℚ :=
      MonoidAlgebra.lift ℚ ℚ (Multiplicative ℕ)
        { toFun := fun n => (0 : ℚ) ^ (Multiplicative.toAdd n)
          map_one' := by simp
          map_mul' := fun a b => by simp [pow_add] }
    have hev : ev (@HopfAlgebraStruct.antipode ℚ (MonoidAlgebra ℚ (Multiplicative ℕ))
        _ _ h.toHopfAlgebraStruct x * x) = ev 1 := congrArg ev hmul
    rw [map_mul, map_one] at hev
    have hevx : ev x = 0 := by
      simp [ev, x]
    rw [hevx, mul_zero] at hev
    norm_num at hev
