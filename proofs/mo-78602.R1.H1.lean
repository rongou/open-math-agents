import OMAReductions.R_mo_78602_R1
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod

namespace Mo78602R1H1

open MeasureTheory Metric Set
open scoped Pointwise

abbrev E := EuclideanSpace ℂ (Fin 2)
abbrev S := sphere (0 : E) 1

private lemma norm_sq_coords (x : E) : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma sphere_coords_sum (x : S) : ‖(x : E) 0‖ ^ 2 + ‖(x : E) 1‖ ^ 2 = 1 := by
  have hx : ‖(x : E)‖ = 1 := by simp
  have h := norm_sq_coords (x : E)
  rw [hx, one_pow] at h
  exact h.symm

/-- Real-linear isometry `T (z₀, z₁) = (-star z₁, star z₀)` on `ℂ²`, orthogonal to `id`. -/
private def orthoMapFun (x : E) : E :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![-(starRingEnd ℂ (x 1)), starRingEnd ℂ (x 0)]

private noncomputable def orthoEquiv : E ≃ₗᵢ[ℝ] E where
  toFun := orthoMapFun
  invFun x := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![starRingEnd ℂ (x 1), -(starRingEnd ℂ (x 0))]
  left_inv x := by
    ext i
    fin_cases i <;> simp [orthoMapFun]
  right_inv x := by
    ext i
    fin_cases i <;> simp [orthoMapFun]
  map_add' x y := by
    ext i
    fin_cases i
    · simp [orthoMapFun]; ring
    · simp [orthoMapFun]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [orthoMapFun, Complex.real_smul]
  norm_map' x := by
    change ‖orthoMapFun x‖ = ‖x‖
    have hsq : ‖orthoMapFun x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_coords, norm_sq_coords]
      simp [orthoMapFun, add_comm]
    nlinarith [norm_nonneg (orthoMapFun x), norm_nonneg x]

private lemma inner_orthoEquiv (x : E) : inner ℂ x (orthoEquiv x) = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [orthoEquiv, orthoMapFun, inner]
  ring

/-- Real-linear isometry swapping the two coordinates of `ℂ²`. -/
private def swapMapFun (x : E) : E :=
  (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![x 1, x 0]

private noncomputable def swapEquiv : E ≃ₗᵢ[ℝ] E where
  toFun := swapMapFun
  invFun := swapMapFun
  left_inv x := by
    ext i
    fin_cases i <;> simp [swapMapFun]
  right_inv x := by
    ext i
    fin_cases i <;> simp [swapMapFun]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [swapMapFun]
  map_smul' r x := by
    ext i
    fin_cases i <;> simp [swapMapFun]
  norm_map' x := by
    change ‖swapMapFun x‖ = ‖x‖
    have hsq : ‖swapMapFun x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_sq_coords, norm_sq_coords]
      simp [swapMapFun, add_comm]
    nlinarith [norm_nonneg (swapMapFun x), norm_nonneg x]

/-- Restriction of a real-linear isometry to the unit sphere `S`. -/
private noncomputable def onSphere (f : E ≃ₗᵢ[ℝ] E) : S ≃ᵐ S where
  toFun x := ⟨f x, by simp [f.norm_map]⟩
  invFun x := ⟨f.symm x, by simp [f.symm.norm_map]⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  measurable_toFun :=
    (f.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable
  measurable_invFun :=
    (f.symm.continuous.comp continuous_subtype_val).subtype_mk _ |>.measurable

/-- Every real-linear isometry of `E` preserves `volume.toSphere`. -/
private lemma toSphere_image_eq (f : E ≃ₗᵢ[ℝ] E) (A : Set S) (hA : MeasurableSet A) :
    (volume : Measure E).toSphere ((onSphere f) '' A) = (volume : Measure E).toSphere A := by
  rw [Measure.toSphere_apply' (volume : Measure E) ((onSphere f).measurableSet_image.mpr hA),
      Measure.toSphere_apply' (volume : Measure E) hA]
  congr 1
  have himg : (Ioo (0 : ℝ) 1 • ((Subtype.val : S → E) '' ((onSphere f) '' A))) =
      f '' (Ioo (0 : ℝ) 1 • ((Subtype.val : S → E) '' A)) := by
    ext y
    constructor
    · rintro ⟨t, ht, z, ⟨w, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨t • (x : E), ⟨t, ht, (x : E), ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      simp [onSphere, map_smul]
    · rintro ⟨v, ⟨t, ht, z, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨t, ht, (onSphere f x : E), ⟨onSphere f x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      simp [onSphere, map_smul]
  have himg2 : f '' (Ioo (0 : ℝ) 1 • ((Subtype.val : S → E) '' A)) =
      f.symm ⁻¹' (Ioo (0 : ℝ) 1 • ((Subtype.val : S → E) '' A)) :=
    f.toEquiv.image_eq_preimage_symm _
  rw [himg, himg2]
  exact f.symm.measurePreserving.measure_preimage_equiv (f := f.symm.toHomeomorph.toMeasurableEquiv) _

/-- The set `{v : E | ‖v 0‖ = ‖v 1‖}` has Lebesgue measure zero in `ℂ²`. -/
private lemma volume_eq_norm_zero :
    (volume : Measure E) {v : E | ‖v 0‖ = ‖v 1‖} = 0 := by
  have hprod_zero : (volume : Measure (ℂ × ℂ)) {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} = 0 := by
    have hmeas : MeasurableSet {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} :=
      isClosed_eq (continuous_norm.comp continuous_fst) (continuous_norm.comp continuous_snd)
        |>.measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
    have hslice : ∀ z₀ : ℂ,
        (volume : Measure ℂ) (Prod.mk z₀ ⁻¹' {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖}) = 0 := by
      intro z₀
      have heq : Prod.mk z₀ ⁻¹' {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} = sphere (0 : ℂ) ‖z₀‖ := by
        ext z₁
        simp [eq_comm]
      rw [heq]
      exact Measure.addHaar_sphere (volume : Measure ℂ) 0 ‖z₀‖
    simp_rw [hslice]
    simp
  have hpi_zero : (volume : Measure (Fin 2 → ℂ)) {f : Fin 2 → ℂ | ‖f 0‖ = ‖f 1‖} = 0 := by
    have hmp := volume_preserving_finTwoArrow ℂ
    have hpre : (MeasurableEquiv.finTwoArrow : (Fin 2 → ℂ) ≃ᵐ (ℂ × ℂ)) ⁻¹'
        {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} = {f : Fin 2 → ℂ | ‖f 0‖ = ‖f 1‖} := rfl
    rw [← hpre, hmp.measure_preimage_equiv]
    exact hprod_zero
  let e : (Fin 2 → ℂ) ≃ₗ[ℝ] E :=
    { toFun := WithLp.toLp 2
      invFun := WithLp.ofLp
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmeas_E : MeasurableSet ({v : E | ‖v 0‖ = ‖v 1‖} : Set E) := by
    have h0 : Continuous (fun v : E => ‖v 0‖) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0).norm
    have h1 : Continuous (fun v : E => ‖v 1‖) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 1).norm
    exact (isClosed_eq h0 h1).measurableSet
  let μ_map : Measure E := Measure.map e.toAddEquiv.toAddMonoidHom (volume : Measure (Fin 2 → ℂ))
  have hmeas_e : Measurable (e.toAddEquiv.toAddMonoidHom : (Fin 2 → ℂ) → E) :=
    e.toContinuousLinearEquiv.continuous.measurable
  have hmp_map : μ_map {v : E | ‖v 0‖ = ‖v 1‖} = 0 := by
    rw [Measure.map_apply hmeas_e hmeas_E]
    exact hpi_zero
  have hhaar : μ_map.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map (volume : Measure (Fin 2 → ℂ)) e.toAddEquiv.toAddMonoidHom
      e.toContinuousLinearEquiv.continuous e.surjective
      (Filter.tendsto_iff_comap.mpr e.toContinuousLinearEquiv.toHomeomorph.comap_cocompact.ge)
  have hsmul := Measure.isAddLeftInvariant_eq_smul (volume : Measure E) μ_map
  rw [hsmul, Measure.smul_apply, hmp_map, smul_zero]

/-- The equator `{x : S | ‖x 0‖^2 = 1/2}` has spherical measure zero. -/
private lemma toSphere_equator_zero :
    (volume : Measure E).toSphere {x : S | ‖(x : E) 0‖ ^ 2 = 1 / 2} = 0 := by
  have hmeas : MeasurableSet ({x : S | ‖(x : E) 0‖ ^ 2 = 1 / 2} : Set S) := by
    have hcont : Continuous (fun x : S => ‖(x : E) 0‖ ^ 2) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0).comp continuous_subtype_val).norm.pow 2
    exact (isClosed_eq hcont continuous_const).measurableSet
  rw [Measure.toSphere_apply' (volume : Measure E) hmeas]
  have hsub : (Ioo (0 : ℝ) 1 • ((Subtype.val : S → E) '' {x : S | ‖(x : E) 0‖ ^ 2 = 1 / 2})) ⊆
      {v : E | ‖v 0‖ = ‖v 1‖} := by
    rintro v ⟨t, ht, z, ⟨x, hx, rfl⟩, rfl⟩
    have hxsum := sphere_coords_sum x
    have hx0 : ‖(x : E) 0‖ ^ 2 = 1 / 2 := hx
    have hx1 : ‖(x : E) 1‖ ^ 2 = 1 / 2 := by linarith
    have hxeq : ‖(x : E) 0‖ = ‖(x : E) 1‖ := by
      nlinarith [norm_nonneg ((x : E) 0), norm_nonneg ((x : E) 1)]
    simp only [mem_ofPred_eq, PiLp.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real]
    rw [hxeq]
  have h0 : (volume : Measure E)
      (Ioo (0 : ℝ) 1 • ((Subtype.val : S → E) '' {x : S | ‖(x : E) 0‖ ^ 2 = 1 / 2})) = 0 :=
    measure_mono_null hsub volume_eq_norm_zero
  rw [h0, mul_zero]

theorem solution : OMA.R_mo_78602_R1.H1 := by
  intro A hA horth
  set μ := (volume : Measure E).toSphere
  set B : Set S := {x : S | 1 / 2 < ‖(x : E) 0‖ ^ 2}
  set B' : Set S := {x : S | ‖(x : E) 0‖ ^ 2 < 1 / 2}
  set EqSet : Set S := {x : S | ‖(x : E) 0‖ ^ 2 = 1 / 2}
  have hcont0 : Continuous (fun x : S => ‖(x : E) 0‖ ^ 2) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) 0).comp continuous_subtype_val).norm.pow 2
  have hB_meas : MeasurableSet B := (isOpen_lt continuous_const hcont0).measurableSet
  -- 1. Disjointness of A and orthoEquiv '' A
  have hdisj : Disjoint A ((onSphere orthoEquiv) '' A) := by
    rw [Set.disjoint_left]
    rintro y hyA ⟨x, hxA, rfl⟩
    exact horth x hxA (onSphere orthoEquiv x) hyA (inner_orthoEquiv x)
  have hA2 : μ A + μ A ≤ μ Set.univ := by
    calc μ A + μ A
        = μ A + μ ((onSphere orthoEquiv) '' A) := by
          rw [toSphere_image_eq orthoEquiv A hA]
      _ = μ (A ∪ (onSphere orthoEquiv) '' A) := by
          rw [measure_union hdisj ((onSphere orthoEquiv).measurableSet_image.mpr hA)]
      _ ≤ μ Set.univ := measure_mono (subset_univ _)
  -- 2. swapEquiv '' B = B'
  have hswapB : (onSphere swapEquiv) '' B = B' := by
    ext y
    constructor
    · rintro ⟨x, hxB, rfl⟩
      have hsum := sphere_coords_sum x
      change 1 / 2 < ‖(x : E) 0‖ ^ 2 at hxB
      change ‖(swapEquiv x : E) 0‖ ^ 2 < 1 / 2
      have h0 : (swapEquiv x : E) 0 = (x : E) 1 := rfl
      rw [h0]
      linarith
    · intro hyB'
      refine ⟨onSphere swapEquiv y, ?_, ?_⟩
      · have hsum := sphere_coords_sum y
        change ‖(y : E) 0‖ ^ 2 < 1 / 2 at hyB'
        change 1 / 2 < ‖(swapEquiv y : E) 0‖ ^ 2
        have h0 : (swapEquiv y : E) 0 = (y : E) 1 := rfl
        rw [h0]
        linarith
      · apply Subtype.ext
        exact swapEquiv.left_inv (y : E)
  -- 3. Set.univ ⊆ B ∪ B' ∪ EqSet
  have huniv : (Set.univ : Set S) ⊆ (B ∪ B') ∪ EqSet := by
    intro x _
    rcases lt_trichotomy (‖(x : E) 0‖ ^ 2) (1 / 2 : ℝ) with hlt | heq | hgt
    · exact Or.inl (Or.inr hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inl hgt)
  have hB2 : μ Set.univ ≤ μ B + μ B := by
    calc μ Set.univ
        ≤ μ ((B ∪ B') ∪ EqSet) := measure_mono huniv
      _ ≤ μ (B ∪ B') + μ EqSet := measure_union_le _ _
      _ = μ (B ∪ B') := by rw [toSphere_equator_zero, add_zero]
      _ ≤ μ B + μ B' := measure_union_le _ _
      _ = μ B + μ B := by rw [← hswapB, toSphere_image_eq swapEquiv B hB_meas]
  -- 4. Conclude μ A ≤ μ B from μ A + μ A ≤ μ B + μ B in ℝ≥0∞
  have h2 : (2 : ENNReal) * μ A ≤ (2 : ENNReal) * μ B := by
    rw [two_mul, two_mul]
    exact hA2.trans hB2
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2

end Mo78602R1H1

theorem OMA.solution : OMA.R_mo_78602_R1.H1 := Mo78602R1H1.solution
