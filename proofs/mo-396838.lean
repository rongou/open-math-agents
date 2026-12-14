import OMAStatements.S_mo_396838

open Matrix

private abbrev R := PowerSeries ℂ
private abbrev K := LaurentSeries ℂ
private noncomputable abbrev toK : R →+* K := algebraMap R K
private noncomputable abbrev tK : K := toK PowerSeries.X

private lemma toK_injective : Function.Injective toK :=
  IsFractionRing.injective R K

private lemma tK_ne_zero : tK ≠ 0 := by
  intro h
  have hX : (PowerSeries.X : R) = 0 := toK_injective (by rw [map_zero]; exact h)
  have := congrArg (PowerSeries.coeff 1) hX
  simp at this

private lemma X_not_isUnit : ¬ IsUnit (PowerSeries.X : R) := by
  intro hu
  rcases hu with ⟨u, hu⟩
  have h1 : PowerSeries.constantCoeff (PowerSeries.X * (u⁻¹ : Rˣ).val) = 1 := by
    rw [← hu]; simp
  rw [map_mul, PowerSeries.constantCoeff_X, zero_mul] at h1
  exact zero_ne_one h1

private lemma val_nonneg (n : ℤ) (u : Rˣ) (y : R)
    (h : tK ^ n * toK u.val = toK y) : 0 ≤ n := by
  by_contra hn
  push Not at hn
  have h1 : toK u.val = tK ^ (-n) * toK y := by
    rw [← h, ← mul_assoc, ← zpow_add₀ tK_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  have h2 : tK ^ (-n) = toK (PowerSeries.X ^ (-n).toNat) := by
    have : (-n) = ((-n).toNat : ℤ) := by omega
    conv_lhs => rw [this, zpow_natCast]
    simp [tK, map_pow]
  rw [h2, ← map_mul] at h1
  have h3 : (u : R) = PowerSeries.X ^ (-n).toNat * y := toK_injective h1
  have hpow : IsUnit (PowerSeries.X ^ (-n).toNat : R) :=
    isUnit_iff_exists_inv.mpr ⟨y * (u⁻¹ : Rˣ).val, by rw [← mul_assoc, ← h3]; simp⟩
  have hXunit : IsUnit (PowerSeries.X : R) := (isUnit_pow_iff (by omega)).mp hpow
  exact X_not_isUnit hXunit

private lemma val_unique (n m : ℤ) (u v : Rˣ)
    (h : tK ^ n * toK u.val = tK ^ m * toK v.val) : n = m := by
  have h1 : tK ^ (n - m) * toK (u * v⁻¹ : Rˣ).val = toK 1 := by
    rw [zpow_sub₀ tK_ne_zero, Units.val_mul, map_mul, map_one]
    have hv : toK (v⁻¹ : Rˣ).val * toK v.val = 1 := by
      rw [← map_mul]; simp
    calc tK ^ n / tK ^ m * (toK u.val * toK (v⁻¹ : Rˣ).val)
        = (tK ^ n * toK u.val) * toK (v⁻¹ : Rˣ).val / tK ^ m := by ring
      _ = (tK ^ m * toK v.val) * toK (v⁻¹ : Rˣ).val / tK ^ m := by rw [h]
      _ = tK ^ m * (toK (v⁻¹ : Rˣ).val * toK v.val) / tK ^ m := by ring
      _ = tK ^ m * 1 / tK ^ m := by rw [hv]
      _ = 1 := by simp [zpow_ne_zero _ tK_ne_zero]
  have h2 : tK ^ (m - n) * toK (v * u⁻¹ : Rˣ).val = toK 1 := by
    rw [zpow_sub₀ tK_ne_zero, Units.val_mul, map_mul, map_one]
    have hu : toK (u⁻¹ : Rˣ).val * toK u.val = 1 := by
      rw [← map_mul]; simp
    calc tK ^ m / tK ^ n * (toK v.val * toK (u⁻¹ : Rˣ).val)
        = (tK ^ m * toK v.val) * toK (u⁻¹ : Rˣ).val / tK ^ n := by ring
      _ = (tK ^ n * toK u.val) * toK (u⁻¹ : Rˣ).val / tK ^ n := by rw [← h]
      _ = tK ^ n * (toK (u⁻¹ : Rˣ).val * toK u.val) / tK ^ n := by ring
      _ = tK ^ n * 1 / tK ^ n := by rw [hu]
      _ = 1 := by simp [zpow_ne_zero _ tK_ne_zero]
  have hn := val_nonneg (n - m) (u * v⁻¹) 1 h1
  have hm := val_nonneg (m - n) (v * u⁻¹) 1 h2
  omega

private lemma factor_R (r : R) (hr : r ≠ 0) :
    ∃ (k : ℕ) (u : Rˣ), r = PowerSeries.X ^ k * u.val := by
  have hirr : Irreducible (PowerSeries.X : R) := by
    refine ⟨X_not_isUnit, ?_⟩
    intro a b hab
    have hcoeff1 : PowerSeries.coeff 1 (a * b) = 1 := by rw [← hab]; simp
    have hcoeff0 : PowerSeries.constantCoeff a * PowerSeries.constantCoeff b = 0 := by
      rw [← map_mul, ← hab, PowerSeries.constantCoeff_X]
    rw [PowerSeries.coeff_one_mul] at hcoeff1
    rcases mul_eq_zero.mp hcoeff0 with ha0 | hb0
    · right
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      apply isUnit_iff_ne_zero.mpr
      intro hb0'
      rw [ha0, hb0'] at hcoeff1
      simp at hcoeff1
    · left
      apply PowerSeries.isUnit_iff_constantCoeff.mpr
      apply isUnit_iff_ne_zero.mpr
      intro ha0'
      rw [ha0', hb0] at hcoeff1
      simp at hcoeff1
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr hirr
  exact ⟨k, u, by rw [hu, mul_comm]⟩

private lemma factor_K (x : K) (hx : x ≠ 0) :
    ∃ (n : ℤ) (u : Rˣ), x = tK ^ n * toK u.val := by
  rcases IsLocalization.mk'_surjective (nonZeroDivisors R) x with ⟨⟨a, b⟩, hab⟩
  dsimp only at hab
  have ha : a ≠ 0 := by
    intro h0
    apply hx
    rw [← hab, h0, IsLocalization.mk'_zero]
  have hb : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
  rcases factor_R a ha with ⟨ka, ua, hua⟩
  rcases factor_R b hb with ⟨kb, ub, hub⟩
  refine ⟨(ka : ℤ) - (kb : ℤ), ua * ub⁻¹, ?_⟩
  have hmul : x * toK (b : R) = toK a := by
    rw [← hab, mul_comm]
    exact IsLocalization.mk'_spec' K a b
  have hub_ne : toK (ub : R) ≠ 0 := by
    intro h0; exact ub.ne_zero (toK_injective (by simpa using h0))
  have hmul' : x * (tK ^ (kb : ℤ) * toK ub.val) = tK ^ (ka : ℤ) * toK ua.val := by
    have h1 : toK (b : R) = tK ^ (kb : ℤ) * toK ub.val := by
      rw [hub, map_mul, map_pow, zpow_natCast]
    have h2 : toK a = tK ^ (ka : ℤ) * toK ua.val := by
      rw [hua, map_mul, map_pow, zpow_natCast]
    rwa [h1, h2] at hmul
  rw [zpow_sub₀ tK_ne_zero, Units.val_mul, map_mul]
  have hub_inv : toK (ub⁻¹ : Rˣ).val = (toK ub.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul]; simp
  rw [hub_inv]
  have htkb : tK ^ (kb : ℤ) ≠ 0 := zpow_ne_zero _ tK_ne_zero
  apply mul_right_cancel₀ (mul_ne_zero htkb hub_ne)
  rw [hmul']
  field_simp

private lemma map_mul_toK (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B).map toK = A.map toK * B.map toK :=
  RingHom.map_mul (RingHom.mapMatrix toK) A B

private lemma map_one_toK : (1 : Matrix (Fin 2) (Fin 2) R).map toK = 1 :=
  RingHom.map_one (RingHom.mapMatrix toK)

private lemma GL2_R_mul_mem (u : GeneralLinearGroup (Fin 2) R) :
    (u.val.map toK).det = toK (u.val.det) :=
  (RingHom.map_det toK u.val).symm

private lemma det_GL2_R_isUnit (u : GeneralLinearGroup (Fin 2) R) :
    IsUnit u.val.det :=
  Matrix.isUnit_iff_isUnit_det _ |>.mp u.isUnit

private noncomputable def swapGL : GeneralLinearGroup (Fin 2) R :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private noncomputable def diagGL (u v : Rˣ) : GeneralLinearGroup (Fin 2) R :=
  ⟨!![u.val, 0; 0, v.val], !![(u⁻¹ : Rˣ).val, 0; 0, (v⁻¹ : Rˣ).val],
   by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private noncomputable def elemLowerGL (r : R) : GeneralLinearGroup (Fin 2) R :=
  ⟨!![1, 0; r, 1], !![1, 0; -r, 1],
   by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private noncomputable def elemUpperGL (r : R) : GeneralLinearGroup (Fin 2) R :=
  ⟨!![1, r; 0, 1], !![1, -r; 0, 1],
   by ext i j; fin_cases i <;> fin_cases j <;> simp,
   by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_396838.main := by
  intro g
  classical
  -- Step 1: Existence of (a, b) with a ≥ b and u, v ∈ GL₂(R)
  have hex : ∃ (a b : ℤ), a ≥ b ∧ ∃ u v : GeneralLinearGroup (Fin 2) R,
      g.val = u.val.map toK * diagonal ![tK ^ a, tK ^ b] * v.val.map toK := by
    have hne : ∃ i j : Fin 2, g.val i j ≠ 0 := by
      by_contra h
      push Not at h
      have h0 : g.val = 0 := Matrix.ext fun i j => h i j
      have h1 : g.val * (g⁻¹ : GeneralLinearGroup (Fin 2) K).val = 1 := g.mul_inv
      rw [h0, zero_mul] at h1
      exact zero_ne_one (congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 0) h1)
    let S : Finset (Fin 2 × Fin 2) := Finset.univ.filter (fun p => g.val p.1 p.2 ≠ 0)
    have hS : S.Nonempty := by
      rcases hne with ⟨i, j, hij⟩
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩⟩
    let valOf : Fin 2 × Fin 2 → ℤ := fun p =>
      if h : g.val p.1 p.2 ≠ 0 then (factor_K (g.val p.1 p.2) h).choose else 0
    have hval_spec : ∀ p, (h : g.val p.1 p.2 ≠ 0) →
        ∃ u : Rˣ, g.val p.1 p.2 = tK ^ (valOf p) * toK u.val := by
      intro p h
      simp only [valOf, dif_pos h]
      exact (factor_K (g.val p.1 p.2) h).choose_spec
    obtain ⟨p0, hp0S, hp0min⟩ := S.exists_min_image valOf hS
    have hp0ne : g.val p0.1 p0.2 ≠ 0 := (Finset.mem_filter.mp hp0S).2
    set b : ℤ := valOf p0
    let L1 : GeneralLinearGroup (Fin 2) R := if p0.1 = 0 then 1 else swapGL
    let R1 : GeneralLinearGroup (Fin 2) R := if p0.2 = 0 then 1 else swapGL
    set M1 : Matrix (Fin 2) (Fin 2) K := L1.val.map toK * g.val * R1.val.map toK
    have hM1_entry : ∀ i j : Fin 2, ∃ r : R, M1 i j = tK ^ b * toK r := by
      have hg_entry : ∀ i j : Fin 2, ∃ r : R, g.val i j = tK ^ b * toK r := by
        intro i j
        by_cases hij : g.val i j = 0
        · exact ⟨0, by simp [hij]⟩
        · obtain ⟨u, hu⟩ := hval_spec (i, j) hij
          have hle : b ≤ valOf (i, j) := hp0min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
          refine ⟨PowerSeries.X ^ (valOf (i, j) - b).toNat * u.val, ?_⟩
          rw [hu, map_mul, map_pow]
          have hpow : tK ^ (valOf (i, j) - b) = toK PowerSeries.X ^ (valOf (i, j) - b).toNat := by
            have : valOf (i, j) - b = ((valOf (i, j) - b).toNat : ℤ) := by omega
            conv_lhs => rw [this, zpow_natCast]
          rw [← hpow, ← mul_assoc, ← zpow_add₀ tK_ne_zero]
          congr 2; omega
      intro i j
      have hL : ∀ x y : Fin 2, ∃ i' : Fin 2, (L1.val.map toK * g.val) x y = g.val i' y := by
        intro x y
        dsimp [L1]
        split_ifs
        · exact ⟨x, by simp⟩
        · fin_cases x
          · exact ⟨1, by simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]⟩
          · exact ⟨0, by simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]⟩
      have hR : ∀ x y : Fin 2, ∃ j' : Fin 2, (L1.val.map toK * g.val * R1.val.map toK) x y = (L1.val.map toK * g.val) x j' := by
        intro x y
        dsimp [R1]
        split_ifs
        · exact ⟨y, by simp⟩
        · fin_cases y
          · exact ⟨1, by simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]⟩
          · exact ⟨0, by simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]⟩
      rcases hR i j with ⟨j', hj'⟩
      rcases hL i j' with ⟨i', hi'⟩
      dsimp only [M1]
      rw [hj', hi']
      exact hg_entry i' j'
    have hM1_00 : M1 0 0 = g.val p0.1 p0.2 := by
      dsimp [M1, L1, R1]
      rcases p0 with ⟨i0, j0⟩
      fin_cases i0 <;> fin_cases j0 <;> simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]
    obtain ⟨u0, hu0⟩ := hval_spec p0 hp0ne
    let L2 : GeneralLinearGroup (Fin 2) R := diagGL u0⁻¹ 1
    set M2 : Matrix (Fin 2) (Fin 2) K := L2.val.map toK * M1
    have hM2_00 : M2 0 0 = tK ^ b := by
      dsimp only [M2, L2]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [diagGL, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_zero, zero_mul, add_zero, hM1_00, hu0]
      change toK (u0⁻¹ : Rˣ).val * (tK ^ b * toK u0.val) = tK ^ b
      rw [← mul_assoc, mul_comm (toK (u0⁻¹ : Rˣ).val), mul_assoc, ← map_mul]
      simp
    obtain ⟨r01, hr01⟩ := hM1_entry 0 1
    obtain ⟨r10, hr10⟩ := hM1_entry 1 0
    obtain ⟨r11, hr11⟩ := hM1_entry 1 1
    set s01 : R := (u0⁻¹ : Rˣ).val * r01
    have hM2_01 : M2 0 1 = tK ^ b * toK s01 := by
      dsimp only [M2, L2, s01]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp only [diagGL, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_zero, zero_mul, add_zero, hr01, map_mul]
      change toK (u0⁻¹ : Rˣ).val * (tK ^ b * toK r01) = tK ^ b * (toK (u0⁻¹ : Rˣ).val * toK r01)
      ring
    have hM2_10 : M2 1 0 = tK ^ b * toK r10 := by
      dsimp [M2, L2]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [diagGL, hr10]
    have hM2_11 : M2 1 1 = tK ^ b * toK r11 := by
      dsimp [M2, L2]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      simp [diagGL, hr11]
    let L3 : GeneralLinearGroup (Fin 2) R := elemLowerGL (-r10)
    let R3 : GeneralLinearGroup (Fin 2) R := elemUpperGL (-s01)
    set M3 : Matrix (Fin 2) (Fin 2) K := L3.val.map toK * M2 * R3.val.map toK
    set c : R := r11 - r10 * s01
    have hM3_eq : M3 = diagonal ![tK ^ b, tK ^ b * toK c] := by
      apply Matrix.ext; intro i j
      dsimp [M3, L3, R3, c]
      fin_cases i <;> fin_cases j <;>
        simp [elemLowerGL, elemUpperGL, Matrix.mul_apply, Fin.sum_univ_two,
          hM2_00, hM2_01, hM2_10, hM2_11, map_sub, map_mul, map_neg] <;> ring
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hdet0 : M3.det = 0 := by
        rw [hM3_eq, hc0, map_zero, mul_zero, det_diagonal]
        simp
      have hdet_ne : M3.det ≠ 0 := by
        dsimp [M3, M2, M1]
        have hunit : IsUnit (L3.val.map toK * (L2.val.map toK * (L1.val.map toK * g.val * R1.val.map toK)) * R3.val.map toK) := by
          refine IsUnit.mul (IsUnit.mul ?_ (IsUnit.mul ?_ (IsUnit.mul (IsUnit.mul ?_ g.isUnit) ?_))) ?_
          · exact (L3.isUnit.map (RingHom.mapMatrix toK))
          · exact (L2.isUnit.map (RingHom.mapMatrix toK))
          · exact (L1.isUnit.map (RingHom.mapMatrix toK))
          · exact (R1.isUnit.map (RingHom.mapMatrix toK))
          · exact (R3.isUnit.map (RingHom.mapMatrix toK))
        exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
      exact hdet_ne hdet0
    obtain ⟨k, u1, hu1⟩ := factor_R c hc_ne
    let L4 : GeneralLinearGroup (Fin 2) R := diagGL 1 u1⁻¹
    set M4 : Matrix (Fin 2) (Fin 2) K := L4.val.map toK * M3
    have hM4_eq : M4 = diagonal ![tK ^ b, tK ^ (b + k)] := by
      apply Matrix.ext; intro i j
      dsimp only [M4, L4]
      rw [hM3_eq]
      fin_cases i <;> fin_cases j <;>
        simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
      · rw [hu1, map_mul, map_pow, zpow_add₀ tK_ne_zero, zpow_natCast]
        have hu1_ne : (HahnSeries.ofPowerSeries ℤ ℂ) u1.val ≠ 0 := by
          intro h0; exact u1.ne_zero (toK_injective (by simpa [toK] using h0))
        field_simp [tK]
        rfl
    let L : GeneralLinearGroup (Fin 2) R := swapGL * L4 * L3 * L2 * L1
    let R_ : GeneralLinearGroup (Fin 2) R := R1 * R3 * swapGL
    have hdiag_swap : swapGL.val.map toK * M4 * swapGL.val.map toK = diagonal ![tK ^ (b + k), tK ^ b] := by
      rw [hM4_eq]
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [swapGL, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨b + k, b, by omega, L⁻¹, R_⁻¹, ?_⟩
    have hLMR : L.val.map toK * g.val * R_.val.map toK = diagonal ![tK ^ (b + k), tK ^ b] := by
      dsimp only [L, R_]
      simp only [Units.val_mul, map_mul_toK]
      calc swapGL.val.map toK * L4.val.map toK * L3.val.map toK * L2.val.map toK * L1.val.map toK *
            g.val * (R1.val.map toK * R3.val.map toK * swapGL.val.map toK)
          = swapGL.val.map toK * M4 * swapGL.val.map toK := by
            dsimp [M4, M3, M2, M1]; simp only [mul_assoc]
        _ = diagonal ![tK ^ (b + k), tK ^ b] := hdiag_swap
    have hLinv : (L⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK * L.val.map toK = 1 := by
      rw [← map_mul_toK, L.inv_mul, map_one_toK]
    have hRinv : R_.val.map toK * (R_⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK = 1 := by
      rw [← map_mul_toK, R_.mul_inv, map_one_toK]
    calc g.val
        = 1 * g.val * 1 := by simp
      _ = ((L⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK * L.val.map toK) * g.val *
          (R_.val.map toK * (R_⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK) := by
          rw [hLinv, hRinv]
      _ = (L⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK *
          (L.val.map toK * g.val * R_.val.map toK) *
          (R_⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK := by
          simp only [mul_assoc]
      _ = (L⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK *
          diagonal ![tK ^ (b + k), tK ^ b] *
          (R_⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK := by
          rw [hLMR]
  -- Step 2: Uniqueness
  rcases hex with ⟨a, b, hab, u0, v0, hg0⟩
  refine ⟨⟨(a, b), hab⟩, ⟨u0, v0, hg0⟩, ?_⟩
  rintro ⟨⟨c, d⟩, hcd⟩ ⟨u1, v1, hg1⟩
  have heq : (u1⁻¹ * u0).val.map toK * diagonal ![tK ^ a, tK ^ b] * (v0 * v1⁻¹).val.map toK =
      diagonal ![tK ^ c, tK ^ d] := by
    have hU : (u1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK * u1.val.map toK = 1 := by
      rw [← map_mul_toK, u1.inv_mul, map_one_toK]
    have hV : v1.val.map toK * (v1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK = 1 := by
      rw [← map_mul_toK, v1.mul_inv, map_one_toK]
    simp only [Units.val_mul, map_mul_toK]
    calc (u1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK * u0.val.map toK *
          diagonal ![tK ^ a, tK ^ b] * (v0.val.map toK * (v1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK)
        = (u1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK *
          (u0.val.map toK * diagonal ![tK ^ a, tK ^ b] * v0.val.map toK) *
          (v1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK := by simp only [mul_assoc]
      _ = (u1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK *
          (u1.val.map toK * diagonal ![tK ^ c, tK ^ d] * v1.val.map toK) *
          (v1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK := by rw [← hg0, hg1]
      _ = ((u1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK * u1.val.map toK) *
          diagonal ![tK ^ c, tK ^ d] *
          (v1.val.map toK * (v1⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK) := by simp only [mul_assoc]
      _ = diagonal ![tK ^ c, tK ^ d] := by rw [hU, hV, one_mul, mul_one]
  have hsum : a + b = c + d := by
    have hdet := congrArg Matrix.det heq
    simp only [Matrix.det_mul, det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, GL2_R_mul_mem] at hdet
    obtain ⟨du, hdu⟩ := det_GL2_R_isUnit (u1⁻¹ * u0)
    obtain ⟨dv, hdv⟩ := det_GL2_R_isUnit (v0 * v1⁻¹)
    rw [← hdu, ← hdv] at hdet
    have hdet' : tK ^ (a + b) * toK (du * dv : Rˣ).val = tK ^ (c + d) * toK (1 : Rˣ).val := by
      rw [zpow_add₀ tK_ne_zero, zpow_add₀ tK_ne_zero, Units.val_mul, map_mul, Units.val_one, map_one, mul_one]
      linear_combination hdet
    exact val_unique (a + b) (c + d) (du * dv) 1 hdet'
  have hle : ∀ (a' b' c' d' : ℤ) (U V : GeneralLinearGroup (Fin 2) R),
      a' ≥ b' →
      U.val.map toK * diagonal ![tK ^ a', tK ^ b'] * V.val.map toK = diagonal ![tK ^ c', tK ^ d'] →
      b' ≤ d' := by
    intro a' b' c' d' U V hab' hUV
    have hscaled : tK ^ (-b') • (U.val.map toK * diagonal ![tK ^ a', tK ^ b'] * V.val.map toK) =
        tK ^ (-b') • diagonal ![tK ^ c', tK ^ d'] := congrArg (tK ^ (-b') • ·) hUV
    have hD : tK ^ (-b') • diagonal ![tK ^ a', tK ^ b'] =
        (diagonal ![PowerSeries.X ^ (a' - b').toNat, (1 : R)]).map toK := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j
      · simp only [Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, Matrix.map_apply]
        change tK ^ (-b') * tK ^ a' = toK (PowerSeries.X ^ (a' - b').toNat)
        rw [← zpow_add₀ tK_ne_zero, show -b' + a' = ((a' - b').toNat : ℤ) by omega, zpow_natCast]
        simp [tK, map_pow]
      · simp
      · simp
      · simp only [Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, Matrix.map_apply]
        change tK ^ (-b') * tK ^ b' = toK 1
        rw [← zpow_add₀ tK_ne_zero, neg_add_cancel, zpow_zero, map_one]
    have hsmul : ∀ (c : K) (A B C : Matrix (Fin 2) (Fin 2) K),
        c • (A * B * C) = A * (c • B) * C := fun c A B C => by
      apply Matrix.ext; intro i j
      simp [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two]; ring
    have hLHS : tK ^ (-b') • (U.val.map toK * diagonal ![tK ^ a', tK ^ b'] * V.val.map toK) =
        (U.val * diagonal ![PowerSeries.X ^ (a' - b').toNat, (1 : R)] * V.val).map toK := by
      rw [hsmul, hD]
      simp only [← map_mul_toK]
    rw [hLHS] at hscaled
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 1 1) hscaled
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h11
    have h11' : tK ^ (d' - b') * toK (1 : Rˣ).val =
        toK ((U.val * diagonal ![PowerSeries.X ^ (a' - b').toNat, (1 : R)] * V.val) 1 1) := by
      rw [Units.val_one, map_one, mul_one, h11, ← zpow_add₀ tK_ne_zero]
      congr 1; omega
    have hnn := val_nonneg (d' - b') 1 _ h11'
    omega
  have hbd : b ≤ d := hle a b c d (u1⁻¹ * u0) (v0 * v1⁻¹) hab heq
  have hdb : d ≤ b := by
    have heq' : (u0⁻¹ * u1).val.map toK * diagonal ![tK ^ c, tK ^ d] * (v1 * v0⁻¹).val.map toK =
        diagonal ![tK ^ a, tK ^ b] := by
      have hU : (u0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK * u0.val.map toK = 1 := by
        rw [← map_mul_toK, u0.inv_mul, map_one_toK]
      have hV : v0.val.map toK * (v0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK = 1 := by
        rw [← map_mul_toK, v0.mul_inv, map_one_toK]
      simp only [Units.val_mul, map_mul_toK]
      calc (u0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK * u1.val.map toK *
            diagonal ![tK ^ c, tK ^ d] * (v1.val.map toK * (v0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK)
          = (u0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK *
            (u1.val.map toK * diagonal ![tK ^ c, tK ^ d] * v1.val.map toK) *
            (v0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK := by simp only [mul_assoc]
        _ = (u0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK *
            (u0.val.map toK * diagonal ![tK ^ a, tK ^ b] * v0.val.map toK) *
            (v0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK := by rw [← hg1, hg0]
        _ = ((u0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK * u0.val.map toK) *
            diagonal ![tK ^ a, tK ^ b] *
            (v0.val.map toK * (v0⁻¹ : GeneralLinearGroup (Fin 2) R).val.map toK) := by simp only [mul_assoc]
        _ = diagonal ![tK ^ a, tK ^ b] := by rw [hU, hV, one_mul, mul_one]
    exact hle c d a b (u0⁻¹ * u1) (v1 * v0⁻¹) hcd heq'
  ext <;> dsimp <;> omega
