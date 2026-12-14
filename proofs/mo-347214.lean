import OMAStatements.S_mo_347214

private noncomputable def toCircle1 (z : {z : ℂ // z ≠ 0}) : Circle :=
  ⟨(‖z.1‖⁻¹ : ℂ) * z.1, by
    simp only [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk,
      mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr z.2)⟩

private def ofCircle1 (u : Circle) : {z : ℂ // z ≠ 0} :=
  ⟨u.1, by
    intro h
    have h1 : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
    rw [h, norm_zero] at h1
    exact zero_ne_one h1⟩

private lemma continuous_toCircle1 : Continuous toCircle1 := by
  apply Continuous.subtype_mk
  exact (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val)).inv₀
    (fun z => by
      simp only [Function.comp_apply, ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
      exact z.2) |>.mul continuous_subtype_val

private lemma continuous_ofCircle1 : Continuous ofCircle1 :=
  continuous_subtype_val.subtype_mk _

private lemma toCircle1_ofCircle1 (u : Circle) : toCircle1 (ofCircle1 u) = u := by
  ext
  simp [toCircle1, ofCircle1, Circle.norm_coe u]

private lemma radial_ne_zero (t : unitInterval) (z : {z : ℂ // z ≠ 0}) :
    (((1 - (t : ℝ)) * ‖z.1‖⁻¹ + (t : ℝ) : ℝ) : ℂ) * z.1 ≠ 0 := by
  apply mul_ne_zero _ z.2
  rw [ne_eq, Complex.ofReal_eq_zero]
  have hz : 0 < ‖z.1‖ := norm_pos_iff.mpr z.2
  have hinv : 0 < ‖z.1‖⁻¹ := inv_pos.mpr hz
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  rcases eq_or_lt_of_le ht0 with ht | ht
  · rw [← ht]; linarith
  · have : 0 ≤ (1 - (t : ℝ)) * ‖z.1‖⁻¹ := mul_nonneg (by linarith) hinv.le
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_347214.main := by
  intro n
  let f : C(Fin n → {z : ℂ // z ≠ 0}, Fin n → Circle) :=
    ⟨fun x i => toCircle1 (x i), continuous_pi (fun i => continuous_toCircle1.comp (continuous_apply i))⟩
  let g : C(Fin n → Circle, Fin n → {z : ℂ // z ≠ 0}) :=
    ⟨fun x i => ofCircle1 (x i), continuous_pi (fun i => continuous_ofCircle1.comp (continuous_apply i))⟩
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · refine ⟨⟨⟨fun p i => ⟨(((1 - (p.1 : ℝ)) * ‖(p.2 i).1‖⁻¹ + (p.1 : ℝ) : ℝ) : ℂ) * (p.2 i).1,
        radial_ne_zero p.1 (p.2 i)⟩, ?_⟩, ?_, ?_⟩⟩
    · refine continuous_pi (fun i => Continuous.subtype_mk ?_ _)
      have h1 : Continuous (fun p : unitInterval × (Fin n → {z : ℂ // z ≠ 0}) => (p.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      have h2 : Continuous (fun p : unitInterval × (Fin n → {z : ℂ // z ≠ 0}) => (p.2 i).1) :=
        continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
      have h3 : Continuous (fun p : unitInterval × (Fin n → {z : ℂ // z ≠ 0}) => ‖(p.2 i).1‖⁻¹) :=
        (continuous_norm.comp h2).inv₀ (fun p => norm_ne_zero_iff.mpr (p.2 i).2)
      exact (Complex.continuous_ofReal.comp (((continuous_const.sub h1).mul h3).add h1)).mul h2
    · intro x
      funext i
      ext
      simp [f, g, toCircle1, ofCircle1]
      rfl
    · intro x
      funext i
      ext
      simp
  · have hfg : f.comp g = ContinuousMap.id _ := by
      ext x i
      exact congrArg Subtype.val (toCircle1_ofCircle1 (x i))
    rw [hfg]
