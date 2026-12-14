import OMAStatements.S_mo_309309

/-
Crux. Let f₊ and f₋ have constant coefficients 1 and -1, respectively.
For every s : unitInterval, z : ℂ and v : Fin 1 → ℝ, put
  w = exp ((s : ℝ) * π * I) * (z.im + v 0 * I)
and set Tₛ(z, v) = (z.re + w.re * I, fun _ => w.im).
For every t : ℝ, let Aₛ(z, t, v) apply Tₛ to (z, v) and preserve t.
Extend Aₛ and Tₛ to the one-point compactifications by fixing infinity.
Then H(s, x) = Tₛ(collapse 1 f₊ (Aₛ x)) is continuous on
unitInterval × OnePoint (Ambient 1). For every x : OnePoint (Ambient 1),
H(0, x) = collapse 1 f₊ x and H(1, x) = collapse 1 f₋ x.
For every s : unitInterval, H(s, OnePoint.infty) = OnePoint.infty.
-/

open Set Topology
open OMA.S_mo_309309

noncomputable section

private def extendByInfinity {D X Y : Type*} (j : D → X) (f : D → Y)
    (x : X) : OnePoint Y := by
  classical
  exact if h : x ∈ range j then OnePoint.some (f h.choose) else OnePoint.infty

private theorem extend_apply {D X Y : Type*} {j : D → X} (hj : Function.Injective j)
    (f : D → Y) (d : D) : extendByInfinity j f (j d) = OnePoint.some (f d) := by
  classical
  have h : j d ∈ range j := mem_range_self d
  simp only [extendByInfinity, dif_pos h, hj h.choose_spec]

private theorem extend_apply_outside {D X Y : Type*} {j : D → X} (f : D → Y)
    {x : X} (h : x ∉ range j) : extendByInfinity j f x = OnePoint.infty := by
  classical
  simp [extendByInfinity, h]

-- Properness makes the preimage of a compact set away from infinity compact.
private theorem continuous_extend {D X Y : Type*}
    [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {j : D → X} {f : D → Y} (hj : IsOpenEmbedding j) (hf : IsProperMap f) :
    Continuous (extendByInfinity j f) := by
  rw [continuous_def]
  intro U hU
  by_cases h : OnePoint.infty ∈ U
  · have heq : extendByInfinity j f ⁻¹' U =
        (j '' (f ⁻¹' ((OnePoint.some : Y → OnePoint Y) ⁻¹' U)ᶜ))ᶜ := by
      ext x
      rcases em (x ∈ range j) with ⟨d, rfl⟩ | hx
      · simp [extend_apply hj.injective, hj.injective.mem_set_image]
      · have hx' : x ∉ j '' (f ⁻¹' ((OnePoint.some : Y → OnePoint Y) ⁻¹' U)ᶜ) :=
          fun hx' => hx (image_subset_range _ _ hx')
        change extendByInfinity j f x ∈ U ↔
          x ∉ j '' (f ⁻¹' ((OnePoint.some : Y → OnePoint Y) ⁻¹' U)ᶜ)
        rw [extend_apply_outside f hx]
        exact ⟨fun _ => hx', fun _ => h⟩
    rw [heq]
    exact ((hf.isCompact_preimage
      ((OnePoint.isOpen_iff_of_mem h).mp hU).2).image hj.continuous).isClosed.isOpen_compl
  · have heq : extendByInfinity j f ⁻¹' U =
        j '' (f ⁻¹' ((OnePoint.some : Y → OnePoint Y) ⁻¹' U)) := by
      ext x
      rcases em (x ∈ range j) with ⟨d, rfl⟩ | hx
      · simp [extend_apply hj.injective, hj.injective.mem_set_image]
      · have hx' : x ∉ j '' (f ⁻¹' ((OnePoint.some : Y → OnePoint Y) ⁻¹' U)) :=
          fun hx' => hx (image_subset_range _ _ hx')
        simp [extend_apply_outside f hx, h, hx']
    rw [heq]
    exact hj.isOpenMap _ ((hU.preimage OnePoint.continuous_coe).preimage hf.continuous)

private theorem continuous_onePoint_family {P X : Type*}
    [TopologicalSpace P] [CompactSpace P] [T2Space P]
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (e : (P × X) ≃ₜ (P × X)) :
    Continuous (fun x : P × OnePoint X =>
      x.2.elim OnePoint.infty (fun y => OnePoint.some (e (x.1, y)).2)) := by
  let j : P × X → P × OnePoint X := Prod.map id OnePoint.some
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  have hf : IsProperMap (Prod.snd ∘ e) := isProperMap_snd_of_compactSpace.comp e.isProperMap
  convert continuous_extend hj hf using 1
  funext ⟨p, x⟩
  induction x using OnePoint.rec with
  | infty =>
    change OnePoint.infty = _
    symm
    apply extend_apply_outside
    rintro ⟨⟨q, y⟩, h⟩
    exact OnePoint.coe_ne_infty y (congrArg Prod.snd h)
  | coe x => exact (extend_apply hj.injective (Prod.snd ∘ e) (p, x)).symm

open scoped Manifold ContDiff

private def positiveFrame : TangentFraming where
  coefficient := fun _ => 1
  smooth := contMDiff_const
  nonzero := fun _ => one_ne_zero

private def negativeFrame : TangentFraming where
  coefficient := fun _ => -1
  smooth := contMDiff_const
  nonzero := fun _ => neg_ne_zero.mpr one_ne_zero

private abbrev PuncturedAmbient := {x : Ambient 1 // x.1 ≠ 0}

private def collapseCoordinates (x : PuncturedAmbient) :
    Circle × NormalCoordinates 1 :=
  let p := radialProjection x.val.1 x.property
  (p, (⟨Real.log ‖x.val.1‖, x.val.2.1⟩ : ℂ) * p, x.val.2.2)

private def inverseCoordinates (x : Circle × NormalCoordinates 1) :
    PuncturedAmbient :=
  let w := x.2.1 / (x.1 : ℂ)
  ⟨((Real.exp w.re : ℂ) * x.1, w.im, x.2.2),
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Circle.coe_ne_zero _)⟩

private theorem norm_exp_mul_circle (a : ℝ) (p : Circle) :
    ‖(Real.exp a : ℂ) * p‖ = Real.exp a := by
  simp [Circle.norm_coe]

private theorem radial_exp_mul_circle (a : ℝ) (p : Circle)
    (h : (Real.exp a : ℂ) * p ≠ 0) :
    radialProjection ((Real.exp a : ℂ) * p) h = p := by
  apply Subtype.ext
  change ((Real.exp a : ℂ) * p) / (‖(Real.exp a : ℂ) * p‖ : ℂ) = p
  rw [norm_exp_mul_circle, mul_comm, mul_div_cancel_right₀]
  exact Complex.ofReal_ne_zero.mpr (Real.exp_pos a).ne'

-- On the punctured ambient space the positive collapse is projection off a circle.
private def collapseHomeo : PuncturedAmbient ≃ₜ Circle × NormalCoordinates 1 where
  toFun := collapseCoordinates
  invFun := inverseCoordinates
  left_inv := by
    rintro ⟨⟨z, t, v⟩, hz⟩
    have hp := Circle.coe_ne_zero (radialProjection z hz)
    have hnorm := norm_pos_iff.mpr hz
    apply Subtype.ext
    change (inverseCoordinates (collapseCoordinates ⟨(z, t, v), hz⟩)).val = (z, t, v)
    simp only [inverseCoordinates, collapseCoordinates, mul_div_cancel_right₀ _ hp]
    change ((Real.exp (Real.log ‖z‖) : ℂ) * (z / (‖z‖ : ℂ)), t, v) = (z, t, v)
    rw [Real.exp_log hnorm]
    rw [mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm.ne')]
  right_inv := by
    rintro ⟨p, w, v⟩
    let u := w / (p : ℂ)
    change (radialProjection ((Real.exp u.re : ℂ) * p) _,
      (⟨Real.log ‖(Real.exp u.re : ℂ) * p‖, u.im⟩ : ℂ) *
        (radialProjection ((Real.exp u.re : ℂ) * p) _ : ℂ), v) = (p, w, v)
    have hnz : (Real.exp u.re : ℂ) * p ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Circle.coe_ne_zero p)
    have hr := radial_exp_mul_circle u.re p hnz
    refine Prod.ext hr (Prod.ext ?_ rfl)
    have he : (⟨Real.log ‖(Real.exp u.re : ℂ) * (p : ℂ)‖, u.im⟩ : ℂ) = u :=
      Complex.ext ((congrArg Real.log (norm_exp_mul_circle u.re p)).trans
        (Real.log_exp u.re)) rfl
    exact (congrArg₂ (· * ·) he (congrArg (fun q : Circle => (q : ℂ)) hr)).trans
      (div_mul_cancel₀ _ (Circle.coe_ne_zero p))
  continuous_toFun := by
    have hc : Continuous (fun x : PuncturedAmbient =>
        x.val.1 / (‖x.val.1‖ : ℂ)) :=
      (continuous_fst.comp continuous_subtype_val).div (by fun_prop)
        (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.property))
    have hp : Continuous (fun x : PuncturedAmbient =>
        radialProjection x.val.1 x.property) :=
      hc.subtype_mk _
    have hnorm : Continuous (fun x : PuncturedAmbient => ‖x.val.1‖) := by fun_prop
    have hl : Continuous (fun x : PuncturedAmbient => Real.log ‖x.val.1‖) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact ContinuousAt.comp' (f := fun y : PuncturedAmbient => ‖y.val.1‖)
        (Real.continuousAt_log (norm_ne_zero_iff.mpr x.property)) hnorm.continuousAt
    have hm : Continuous (fun x : PuncturedAmbient =>
        (⟨Real.log ‖x.val.1‖, x.val.2.1⟩ : ℂ)) := by
      simp_rw [Complex.mk_eq_add_mul_I]
      fun_prop
    change Continuous collapseCoordinates
    unfold collapseCoordinates
    exact hp.prodMk ((hm.mul hc).prodMk (by fun_prop))
  continuous_invFun := by
    have hd : Continuous (fun x : Circle × NormalCoordinates 1 =>
        x.2.1 / (x.1 : ℂ)) :=
      (by fun_prop : Continuous (fun x : Circle × NormalCoordinates 1 => x.2.1)).div
        (continuous_subtype_val.comp continuous_fst) (fun x => Circle.coe_ne_zero x.1)
    change Continuous inverseCoordinates
    unfold inverseCoordinates
    exact Continuous.subtype_mk (by fun_prop) _

private theorem continuous_positive_collapse : Continuous (collapse 1 positiveFrame) := by
  let j : PuncturedAmbient → OnePoint (Ambient 1) := fun x => OnePoint.some x.val
  have hj : IsOpenEmbedding j :=
    OnePoint.isOpenEmbedding_coe.comp
      ((isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).preimage continuous_fst).isOpenEmbedding_subtypeVal
  have hf : IsProperMap (Prod.snd ∘ collapseHomeo) :=
    isProperMap_snd_of_compactSpace.comp collapseHomeo.isProperMap
  convert continuous_extend hj hf using 1
  funext x
  induction x using OnePoint.rec with
  | infty =>
    change OnePoint.infty = _
    symm
    apply extend_apply_outside
    rintro ⟨y, h⟩
    exact OnePoint.coe_ne_infty y.val h
  | coe x =>
    rcases x with ⟨z, t, v⟩
    by_cases hz : z = 0
    · rw [show collapse 1 positiveFrame (OnePoint.some (z, t, v)) =
          OnePoint.infty by simp [collapse, hz]]
      symm
      apply extend_apply_outside
      rintro ⟨y, h⟩
      exact y.property ((congrArg Prod.fst (OnePoint.some_eq_iff _ _ |>.mp h)).trans hz)
    · let y : PuncturedAmbient := ⟨(z, t, v), hz⟩
      change collapse 1 positiveFrame (j y) =
        extendByInfinity j (Prod.snd ∘ collapseHomeo) (j y)
      rw [extend_apply hj.injective]
      change collapse 1 positiveFrame (OnePoint.some (z, t, v)) =
        OnePoint.some (((⟨Real.log ‖z‖, t⟩ : ℂ) * (radialProjection z hz : ℂ)), v)
      simp only [collapse, OnePoint.elim_some, dif_pos hz, positiveFrame, one_mul,
        Complex.mk_eq_add_mul_I, add_mul, mul_assoc]

open scoped ComplexConjugate

private def spin (a : ℝ) (x : NormalCoordinates 1) : NormalCoordinates 1 :=
  let w := Complex.exp ((a : ℂ) * Complex.I) * (⟨x.1.im, x.2 0⟩ : ℂ)
  (⟨x.1.re, w.re⟩, fun _ => w.im)

private theorem continuous_spin : Continuous (fun x : ℝ × NormalCoordinates 1 =>
    spin x.1 x.2) := by
  unfold spin
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem spin_add (a b : ℝ) (x : NormalCoordinates 1) :
    spin a (spin b x) = spin (a + b) x := by
  rcases x with ⟨z, v⟩
  unfold spin
  dsimp only
  rw [Complex.eta, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

private theorem spin_zero (x : NormalCoordinates 1) : spin 0 x = x := by
  rcases x with ⟨z, v⟩
  simp only [spin, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  change (Complex.mk z.re z.im, fun _ => v 0) = (z, v)
  rw [Complex.eta]
  refine Prod.ext rfl ?_
  funext i
  rw [Subsingleton.elim i 0]

private theorem spin_pi (x : NormalCoordinates 1) :
    spin Real.pi x = (conj x.1, -x.2) := by
  rcases x with ⟨z, v⟩
  simp only [spin, Complex.exp_pi_mul_I, neg_one_mul, Complex.neg_re, Complex.neg_im]
  change (Complex.mk z.re (-z.im), fun _ => -v 0) = (conj z, -v)
  apply Prod.ext
  · exact Complex.ext rfl rfl
  · funext i
    rw [Subsingleton.elim i 0]
    rfl

private def angle (s : unitInterval) : ℝ := (s : ℝ) * Real.pi

private theorem continuous_angle : Continuous angle := by
  unfold angle
  fun_prop

private def normalSpinHomeo : (unitInterval × NormalCoordinates 1) ≃ₜ
    (unitInterval × NormalCoordinates 1) where
  toFun x := (x.1, spin (angle x.1) x.2)
  invFun x := (x.1, spin (-angle x.1) x.2)
  left_inv x := by
    change (x.1, spin (-angle x.1) (spin (angle x.1) x.2)) = x
    rw [spin_add, neg_add_cancel, spin_zero]
  right_inv x := by
    change (x.1, spin (angle x.1) (spin (-angle x.1) x.2)) = x
    rw [spin_add, add_neg_cancel, spin_zero]
  continuous_toFun := continuous_fst.prodMk
    (continuous_spin.comp ((continuous_angle.comp continuous_fst).prodMk continuous_snd))
  continuous_invFun := continuous_fst.prodMk
    (continuous_spin.comp ((continuous_angle.comp continuous_fst).neg.prodMk continuous_snd))

private def ambientRearrange : Ambient 1 ≃ₜ NormalCoordinates 1 × ℝ where
  toFun x := ((x.1, x.2.2), x.2.1)
  invFun x := (x.1.1, x.2, x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private def ambientSpinHomeo : (unitInterval × Ambient 1) ≃ₜ
    (unitInterval × Ambient 1) :=
  let e := ((Homeomorph.refl unitInterval).prodCongr ambientRearrange).trans
    (Homeomorph.prodAssoc _ _ _).symm
  (e.trans (normalSpinHomeo.prodCongr (Homeomorph.refl ℝ))).trans e.symm

private def spinAmbientOnePoint (x : unitInterval × OnePoint (Ambient 1)) :
    OnePoint (Ambient 1) :=
  x.2.elim OnePoint.infty (fun y => OnePoint.some (ambientSpinHomeo (x.1, y)).2)

private def spinNormalOnePoint (x : unitInterval × OnePoint (NormalCoordinates 1)) :
    OnePoint (NormalCoordinates 1) :=
  x.2.elim OnePoint.infty (fun y => OnePoint.some (normalSpinHomeo (x.1, y)).2)

private def framingHomotopy :
    C(unitInterval × OnePoint (Ambient 1), OnePoint (NormalCoordinates 1)) where
  toFun x := spinNormalOnePoint (x.1, collapse 1 positiveFrame (spinAmbientOnePoint x))
  continuous_toFun := (continuous_onePoint_family normalSpinHomeo).comp (continuous_fst.prodMk
    (continuous_positive_collapse.comp (continuous_onePoint_family ambientSpinHomeo)))

private theorem angle_zero : angle 0 = 0 := by simp [angle]
private theorem angle_one : angle 1 = Real.pi := by simp [angle]

private theorem radial_conj (z : ℂ) (hz : z ≠ 0) (hc : conj z ≠ 0) :
    (radialProjection (conj z) hc : ℂ) = conj (radialProjection z hz : ℂ) := by
  change conj z / (‖conj z‖ : ℂ) = conj (z / (‖z‖ : ℂ))
  rw [Complex.norm_conj, map_div₀, Complex.conj_ofReal]

-- At a half-turn, conjugation reverses the tangent term and preserves the radial term.
private theorem collapse_conj (z : ℂ) (t : ℝ) (v : Fin 1 → ℝ) :
    OnePoint.map (fun x : NormalCoordinates 1 => (conj x.1, -x.2))
      (collapse 1 positiveFrame (OnePoint.some (conj z, t, -v))) =
    collapse 1 negativeFrame (OnePoint.some (z, t, v)) := by
  by_cases hz : z = 0
  · simp [collapse, hz]
  · have hc : conj z ≠ 0 := by
      intro h
      apply hz
      simpa using congrArg (starRingEnd ℂ) h
    simp only [collapse, OnePoint.elim_some, dif_pos hc, dif_pos hz, positiveFrame,
      negativeFrame, one_mul, neg_one_mul, OnePoint.map_some]
    rw [radial_conj z hz hc, Complex.norm_conj]
    simp

private theorem framingHomotopy_zero (x : OnePoint (Ambient 1)) :
    framingHomotopy (0, x) = collapse 1 positiveFrame x := by
  have hs (z : ℂ) (t : ℝ) (v : Fin 1 → ℝ) :
      spinAmbientOnePoint (0, OnePoint.some (z, t, v)) = OnePoint.some (z, t, v) := by
    change OnePoint.some ((spin (angle 0) (z, v)).1, t, (spin (angle 0) (z, v)).2) = _
    rw [angle_zero, spin_zero]
  have hn (y : OnePoint (NormalCoordinates 1)) : spinNormalOnePoint (0, y) = y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y =>
      change OnePoint.some (spin (angle 0) y) = OnePoint.some y
      rw [angle_zero, spin_zero]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    obtain ⟨z, t, v⟩ := x
    change spinNormalOnePoint (0, collapse 1 positiveFrame
      (spinAmbientOnePoint (0, OnePoint.some (z, t, v)))) = _
    rw [hs, hn]

private theorem framingHomotopy_one (x : OnePoint (Ambient 1)) :
    framingHomotopy (1, x) = collapse 1 negativeFrame x := by
  have hs (z : ℂ) (t : ℝ) (v : Fin 1 → ℝ) :
      spinAmbientOnePoint (1, OnePoint.some (z, t, v)) = OnePoint.some (conj z, t, -v) := by
    change OnePoint.some ((spin (angle 1) (z, v)).1, t, (spin (angle 1) (z, v)).2) = _
    rw [angle_one, spin_pi]
  have hn (y : OnePoint (NormalCoordinates 1)) :
      spinNormalOnePoint (1, y) = OnePoint.map (fun x => (conj x.1, -x.2)) y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe y =>
      change OnePoint.some (spin (angle 1) y) = OnePoint.some (conj y.1, -y.2)
      rw [angle_one, spin_pi]
  induction x using OnePoint.rec with
  | infty => rfl
  | coe x =>
    obtain ⟨z, t, v⟩ := x
    change spinNormalOnePoint (1, collapse 1 positiveFrame
      (spinAmbientOnePoint (1, OnePoint.some (z, t, v)))) = _
    rw [hs, hn]
    exact collapse_conj z t v

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309309.main) := by
  intro h
  apply h positiveFrame negativeFrame (fun _ => by norm_num [positiveFrame, negativeFrame])
  exact ⟨1, framingHomotopy, framingHomotopy_zero, framingHomotopy_one, fun _ => rfl⟩
