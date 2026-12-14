import OMAStatements.S_mo_440243

/-
Geometric crux: Let t = 2 cos(π/7), d = √(t² − 3), and let Γ be generated in
SL(2, ℝ) by the matrices [0, −1; 1, 0] and [1/2, −(t+d)/2; (t−d)/2, 1/2].
Let q be the right-coset projection and a the fundamental group class of the
loop s ↦ q(rotation(πs/2)), based at q(1), for s ∈ [0, 1]. Then for every
g ∈ π₁(SL(2, ℝ) ⧸ Γ, q(1)), the lift of g from 1 has endpoint 1 if and only if
there exists k ∈ ℤ such that g = (a⁴)ᵏ.
-/

namespace MO440243

open OMA.S_mo_440243 (SL2R)

section Geometry

open Matrix Matrix.SpecialLinearGroup
open scoped Matrix UpperHalfPlane

noncomputable section

private def triangleTrace : ℝ := 2 * Real.cos (Real.pi / 7)

private lemma triangleTrace_sq_gt : 3 < triangleTrace ^ 2 := by
  have hπ := Real.pi_pos
  have hcos := Real.strictAntiOn_cos
    (show Real.pi / 7 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (show Real.pi / 6 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (show Real.pi / 7 < Real.pi / 6 by linarith)
  rw [Real.cos_pi_div_six] at hcos
  unfold triangleTrace
  have hs := Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith only [hs, mul_pos (show 0 < 2 * Real.cos (Real.pi / 7) - Real.sqrt 3 by linarith)
    (show 0 < 2 * Real.cos (Real.pi / 7) + Real.sqrt 3 by linarith)]

private lemma triangleTrace_poly : triangleTrace ^ 3 - triangleTrace ^ 2 - 2 * triangleTrace + 1 = 0 := by
  let s := Real.pi / 7
  have hangle : 4 * s = Real.pi - 3 * s := by dsimp [s]; ring
  have hcos : Real.cos (4 * s) = -Real.cos (3 * s) := by rw [hangle, Real.cos_pi_sub]
  have h4 : Real.cos (4 * s) = 2 * (2 * Real.cos s ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * s = 2 * (2 * s) by ring, Real.cos_two_mul, Real.cos_two_mul]
  rw [h4, Real.cos_three_mul] at hcos
  have hfac : (triangleTrace + 2) *
      (triangleTrace ^ 3 - triangleTrace ^ 2 - 2 * triangleTrace + 1) = 0 := by
    change (2 * Real.cos s + 2) *
      ((2 * Real.cos s) ^ 3 - (2 * Real.cos s) ^ 2 - 2 * (2 * Real.cos s) + 1) = 0
    linear_combination 2 * hcos
  have hpos : 0 < triangleTrace := by
    unfold triangleTrace
    exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  exact (mul_eq_zero.mp hfac).resolve_left (by linarith)

private def gap : ℝ := Real.sqrt (triangleTrace ^ 2 - 3)
private def lower : ℝ := (triangleTrace - gap) / 2
private def upper : ℝ := (triangleTrace + gap) / 2

private lemma lower_mul_upper : lower * upper = 3 / 4 := by
  have h := Real.sq_sqrt (show 0 ≤ triangleTrace ^ 2 - 3 by linarith [triangleTrace_sq_gt])
  change gap ^ 2 = _ at h
  unfold lower upper
  nlinarith only [h]

private lemma lower_add_upper : lower + upper = triangleTrace := by
  unfold lower upper
  ring

private def triangleA : SL2R := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

private def triangleB : SL2R :=
  ⟨!![1 / 2, -upper; lower, 1 / 2], by
    rw [Matrix.det_fin_two_of]
    nlinarith only [lower_mul_upper]⟩

private def halfTurn : SL2R := -1

private lemma triangleA_sq : triangleA ^ 2 = halfTurn := by
  apply Subtype.ext
  change ((triangleA ^ 2 : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [coe_pow, pow_two]
  change !![0, -1; 1, 0] * !![0, -1; 1, 0] = -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  simp [Matrix.mul_fin_two, Matrix.one_fin_two]

private lemma triangleB_cube : triangleB ^ 3 = halfTurn := by
  apply Subtype.ext
  change ((triangleB ^ 3 : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) = _
  rw [coe_pow]
  change (!![1 / 2, -upper; lower, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ) ^ 3 = -1
  rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, pow_two]
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp <;> nlinarith only [lower_mul_upper, congrArg (fun x => x * lower) lower_mul_upper,
      congrArg (fun x => x * upper) lower_mul_upper]

private lemma triangleAB_matrix :
    ((triangleA * triangleB : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![-lower, -(1 / 2); 1 / 2, -upper] := by
  change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![1 / 2, -upper; lower, 1 / 2] = _
  simp [Matrix.mul_fin_two]

private lemma triangleAB_seventh : (triangleA * triangleB) ^ 7 = 1 := by
  apply Subtype.ext
  change (((triangleA * triangleB) ^ 7 : SL2R) : Matrix (Fin 2) (Fin 2) ℝ) = 1
  rw [coe_pow, triangleAB_matrix]
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![-lower, -(1 / 2); 1 / 2, -upper]
  let t := triangleTrace
  change M ^ 7 = 1
  have hsq : M ^ 2 = (-t) • M + (-1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [pow_two]
    unfold M t
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp <;> rw [← lower_add_upper] <;> nlinarith only [lower_mul_upper]
  have hstep (a b : ℝ) :
      (a • M + b • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * M =
        (b - a * t) • M + (-a) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two, hsq]
    module
  have h3 : M ^ 3 = (t ^ 2 - 1) • M + t • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_succ, hsq, hstep]
    module
  have hp : t ^ 3 - t ^ 2 - 2 * t + 1 = 0 := triangleTrace_poly
  have h4 : M ^ 4 = (1 - t ^ 2) • M + (1 - t ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_succ, h3, hstep]
    rw [show t - (t ^ 2 - 1) * t = 1 - t ^ 2 by linear_combination -hp]
    module
  have h5 : M ^ 5 = t • M + (t ^ 2 - 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show (5 : ℕ) = 4 + 1 by norm_num, pow_succ, h4, hstep]
    rw [show 1 - t ^ 2 - (1 - t ^ 2) * t = t by linear_combination hp]
    module
  have h6 : M ^ 6 = (-1 : ℝ) • M + (-t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show (6 : ℕ) = 5 + 1 by norm_num, pow_succ, h5, hstep]
    module
  rw [show (7 : ℕ) = 6 + 1 by norm_num, pow_succ, h6, hstep]
  module

private def triangleSubgroup : Subgroup SL2R := Subgroup.closure {triangleA, triangleB}

private lemma triangleA_mem : triangleA ∈ triangleSubgroup := Subgroup.subset_closure (by simp)
private lemma triangleB_mem : triangleB ∈ triangleSubgroup := Subgroup.subset_closure (by simp)

private def rotation (u : Circle) : SL2R :=
  ⟨!![(u : ℂ).re, -(u : ℂ).im; (u : ℂ).im, (u : ℂ).re], by
    rw [Matrix.det_fin_two_of]
    have hu := Circle.normSq_coe u
    rw [Complex.normSq_apply] at hu
    nlinarith only [hu]⟩

private lemma continuous_rotation : Continuous rotation := by
  apply continuous_induced_rng.mpr
  change Continuous (fun u : Circle =>
    !![(u : ℂ).re, -(u : ℂ).im; (u : ℂ).im, (u : ℂ).re])
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtype_val
  fun_prop

private lemma stabilizer_iff (g : SL2R) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  change (mapGL ℝ g) • UpperHalfPlane.I = UpperHalfPlane.I ↔ _
  exact UpperHalfPlane.gl_smul_I_eq_I_iff_of_pos (by simp)

private lemma rotation_fixes (u : Circle) : rotation u • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply (stabilizer_iff _).mpr
  exact ⟨rfl, rfl⟩

private def stabilizerCircle (g : SL2R) (hg : g • UpperHalfPlane.I = UpperHalfPlane.I) :
    Circle :=
  ⟨⟨g 0 0, g 1 0⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    obtain ⟨h₁, h₂⟩ := (stabilizer_iff g).mp hg
    have hdet := det_coe g
    rw [Matrix.det_fin_two, ← h₁, h₂] at hdet
    rw [← sq_eq_sq₀ (norm_nonneg _) (show 0 ≤ (1 : ℝ) by norm_num),
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simpa using hdet⟩

private lemma rotation_stabilizerCircle (g : SL2R) (hg : g • UpperHalfPlane.I = UpperHalfPlane.I) :
    rotation (stabilizerCircle g hg) = g := by
  obtain ⟨h₁, h₂⟩ := (stabilizer_iff g).mp hg
  apply Subtype.ext
  rw [Matrix.eta_fin_two (g : Matrix (Fin 2) (Fin 2) ℝ), ← h₁, h₂]
  rfl

private lemma stabilizerCircle_rotation (u : Circle) :
    stabilizerCircle (rotation u) (rotation_fixes u) = u := by
  apply Circle.ext
  exact Complex.ext rfl rfl

private def rotationFactor (g : SL2R) : SL2R :=
  (g • UpperHalfPlane.I).toSL2R⁻¹ * g

private lemma rotationFactor_fixes (g : SL2R) :
    rotationFactor g • UpperHalfPlane.I = UpperHalfPlane.I := by
  rw [rotationFactor, mul_smul]
  generalize g • UpperHalfPlane.I = z
  conv_lhs => arg 2; rw [← UpperHalfPlane.toSL2R_smul_I z]
  exact inv_smul_smul _ _

private lemma continuous_rotationFactor : Continuous rotationFactor := by
  unfold rotationFactor
  exact (UpperHalfPlane.continuous_toSL2R.comp (continuous_id.smul continuous_const)).inv.mul
    continuous_id

private def sl2Homeomorph : SL2R ≃ₜ ℍ × Circle where
  toFun g := (g • UpperHalfPlane.I, stabilizerCircle (rotationFactor g) (rotationFactor_fixes g))
  invFun p := p.1.toSL2R * rotation p.2
  left_inv g := by
    simp only [rotation_stabilizerCircle, rotationFactor, mul_inv_cancel_left]
  right_inv := by
    rintro ⟨z, u⟩
    have h₁ : (z.toSL2R * rotation u) • UpperHalfPlane.I = z := by
      rw [mul_smul, rotation_fixes, UpperHalfPlane.toSL2R_smul_I]
    refine Prod.ext h₁ ?_
    have h₂ : rotationFactor (z.toSL2R * rotation u) = rotation u := by
      rw [rotationFactor, h₁, inv_mul_cancel_left]
    apply Circle.ext
    apply Complex.ext
    · change rotationFactor (z.toSL2R * rotation u) 0 0 = _
      rw [h₂]
      rfl
    · change rotationFactor (z.toSL2R * rotation u) 1 0 = _
      rw [h₂]
      rfl
  continuous_toFun := by
    refine (continuous_id.smul continuous_const).prodMk ?_
    apply continuous_induced_rng.mpr
    change Continuous (fun g => (⟨rotationFactor g 0 0, rotationFactor g 1 0⟩ : ℂ))
    have h₁ := Matrix.SpecialLinearGroup.continuous_apply _ continuous_rotationFactor (0 : Fin 2)
    have h₂ := Matrix.SpecialLinearGroup.continuous_apply _ continuous_rotationFactor (1 : Fin 2)
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((_root_.continuous_apply 0 |>.comp h₁).prodMk (_root_.continuous_apply 0 |>.comp h₂))
  continuous_invFun :=
    (UpperHalfPlane.continuous_toSL2R.comp continuous_fst).mul
      (continuous_rotation.comp continuous_snd)

private lemma sl2PathConnected : PathConnectedSpace SL2R :=
  sl2Homeomorph.symm.surjective.pathConnectedSpace sl2Homeomorph.symm.continuous

private lemma compactQuotientOfOrbit (Γ : Subgroup SL2R) (K : Set ℍ) (hK : IsCompact K)
    (h : ∀ z : ℍ, ∃ γ : Γ, (γ : SL2R) • z ∈ K) : CompactSpace (SL2R ⧸ Γ) := by
  let L := (fun g : SL2R => g • UpperHalfPlane.I) ⁻¹' K
  have hL : IsCompact L := UpperHalfPlane.isProperMap_smul_I.isCompact_preimage hK
  let q (g : SL2R) : SL2R ⧸ Γ := QuotientGroup.mk g⁻¹
  have hq : Continuous q := continuous_quotient_mk'.comp continuous_inv
  have hsurj : q '' L = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨γ, hγ⟩ := h (g⁻¹ • UpperHalfPlane.I)
    refine ⟨(γ : SL2R) * g⁻¹, ?_, ?_⟩
    · change ((γ : SL2R) * g⁻¹) • UpperHalfPlane.I ∈ K
      simpa only [mul_smul] using hγ
    · apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply]
      change (((γ : SL2R) * g⁻¹)⁻¹)⁻¹ * g ∈ Γ
      simpa only [inv_inv, mul_assoc, inv_mul_cancel, mul_one] using γ.property
  exact ⟨hsurj ▸ hL.image hq⟩

private lemma gap_sq : gap ^ 2 = triangleTrace ^ 2 - 3 :=
  Real.sq_sqrt (by linarith [triangleTrace_sq_gt])

private lemma gap_pos : 0 < gap := Real.sqrt_pos.2 (by linarith [triangleTrace_sq_gt])

private lemma trace_pos : 0 < triangleTrace := by
  unfold triangleTrace
  exact mul_pos (by norm_num) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)

private lemma trace_lt_two : triangleTrace < 2 := by
  have h := Real.strictAntiOn_cos (show 0 ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show Real.pi / 7 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
    (show 0 < Real.pi / 7 by positivity)
  rw [Real.cos_zero] at h
  unfold triangleTrace
  linarith

private lemma gap_lt_one : gap < 1 := by
  nlinarith only [gap_sq, gap_pos, mul_pos (sub_pos.mpr trace_lt_two)
    (show 0 < 2 + triangleTrace by linarith [trace_pos])]

private lemma lower_pos : 0 < lower := by
  have hu : 0 < upper := by unfold upper; linarith [trace_pos, gap_pos]
  by_contra! h
  linarith [mul_nonpos_of_nonpos_of_nonneg h hu.le, lower_mul_upper]

private lemma lower_lt_upper : lower < upper := by
  unfold lower upper
  linarith [gap_pos]

-- Track all three conjugate matrices using the same integral coefficients.
private abbrev IntegralPolynomial := Fin 3 → ℤ
private abbrev Coefficients := Fin 4 → IntegralPolynomial
private abbrev Mat₂ := Matrix (Fin 2) (Fin 2) ℂ

private def evaluate (t : ℂ) (p : IntegralPolynomial) : ℂ :=
  p 0 + p 1 * t + p 2 * t ^ 2

private lemma evaluate_add (t : ℂ) (p q : IntegralPolynomial) :
    evaluate t (p + q) = evaluate t p + evaluate t q := by
  simp only [evaluate, Pi.add_apply, Int.cast_add]
  ring

private lemma evaluate_neg (t : ℂ) (p : IntegralPolynomial) :
    evaluate t (-p) = -evaluate t p := by
  simp only [evaluate, Pi.neg_apply, Int.cast_neg]
  ring

private lemma evaluate_sub (t : ℂ) (p q : IntegralPolynomial) :
    evaluate t (p - q) = evaluate t p - evaluate t q := by
  simp only [sub_eq_add_neg, evaluate_add, evaluate_neg]

private def timesTrace (p : IntegralPolynomial) : IntegralPolynomial :=
  ![-p 2, p 0 + 2 * p 2, p 1 + p 2]

private lemma evaluate_timesTrace (t : ℂ) (ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0)
    (p : IntegralPolynomial) : evaluate t (timesTrace p) = t * evaluate t p := by
  simp [evaluate, timesTrace]
  linear_combination -(p 2 : ℂ) * ht

private def rightA (c : Coefficients) : Coefficients :=
  ![-c 1 - timesTrace (c 2) - c 3, c 0 + c 2 - timesTrace (c 3), c 3, -c 2]

private def rightB (c : Coefficients) : Coefficients :=
  ![-c 2, -c 3, c 0 + c 2, c 1 + c 3]

private def form (t : ℂ) (A B : Mat₂) (p : Coefficients) : Mat₂ :=
  evaluate t (p 0) • (1 : Mat₂) + evaluate t (p 1) • A +
    evaluate t (p 2) • B + evaluate t (p 3) • (A * B)

private lemma form_rightA (t : ℂ) (A B : Mat₂)
    (ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0)
    (ha : A * A = -1) (hab : B * A = -(A * B) + A - t • (1 : Mat₂))
    (p : Coefficients) : form t A B (rightA p) = form t A B p * A := by
  have ha' : A * B * A = B - 1 - t • A := by
    rw [mul_assoc, hab, mul_sub, mul_add, mul_neg, ← mul_assoc, ha, neg_mul, one_mul,
      neg_neg, mul_smul_comm, mul_one]
    simp [sub_eq_add_neg]
  simp [form, rightA, evaluate_add, evaluate_neg, evaluate_sub, evaluate_timesTrace t ht,
    add_mul, smul_mul_assoc, ha, hab, ha']
  module

private lemma form_rightB (t : ℂ) (A B : Mat₂) (hb : B * B = B - 1)
    (p : Coefficients) : form t A B (rightB p) = form t A B p * B := by
  have hb' : A * B * B = A * B - A := by rw [mul_assoc, hb, mul_sub, mul_one]
  simp [form, rightB, evaluate_add, evaluate_neg, add_mul, smul_mul_assoc, hb, hb']
  module

private def wordCoefficients (w : List Bool) : Coefficients :=
  w.foldl (fun c b => if b then rightB c else rightA c) ![![1, 0, 0], 0, 0, 0]

private lemma wordCoefficients_spec (t : ℂ) (A B : Mat₂)
    (ht : t ^ 3 - t ^ 2 - 2 * t + 1 = 0)
    (ha : A * A = -1) (hb : B * B = B - 1)
    (hab : B * A = -(A * B) + A - t • (1 : Mat₂)) (w : List Bool) :
    form t A B (wordCoefficients w) =
      w.foldl (fun a b => a * if b then B else A) 1 := by
  have h (c : Coefficients) (w : List Bool) :
      form t A B (w.foldl (fun c b => if b then rightB c else rightA c) c) =
        w.foldl (fun a b => a * if b then B else A) (form t A B c) := by
    induction w generalizing c with
    | nil => rfl
    | cons b w ih =>
      cases b <;> simp [ih, form_rightA t A B ht ha hab, form_rightB t A B hb]
  rw [wordCoefficients, h]
  simp [form, evaluate]

private noncomputable def embeddingAngle (k : Fin 3) : ℝ :=
  ((2 * k.val + 1 : ℕ) : ℝ) * Real.pi / 7

private noncomputable def embeddingTrace (k : Fin 3) : ℝ :=
  2 * Real.cos (embeddingAngle k)

private lemma embeddingAngle_bounds (k : Fin 3) :
    embeddingAngle k ∈ Set.Ioo 0 Real.pi := by
  fin_cases k <;> norm_num [embeddingAngle] <;> constructor <;> linarith [Real.pi_pos]

private lemma embeddingTrace_cubic (k : Fin 3) :
    embeddingTrace k ^ 3 - embeddingTrace k ^ 2 - 2 * embeddingTrace k + 1 = 0 := by
  let s := embeddingAngle k
  have ha : 4 * s = ((2 * k.val + 1 : ℕ) : ℝ) * Real.pi - 3 * s := by
    dsimp [s, embeddingAngle]
    ring
  have hcos : Real.cos (4 * s) = -Real.cos (3 * s) := by
    rw [ha, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp [pow_succ, pow_mul]
  have h4 : Real.cos (4 * s) = 2 * (2 * Real.cos s ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * s = 2 * (2 * s) by ring, Real.cos_two_mul, Real.cos_two_mul]
  rw [h4, Real.cos_three_mul] at hcos
  have hfac : (embeddingTrace k + 2) *
      (embeddingTrace k ^ 3 - embeddingTrace k ^ 2 - 2 * embeddingTrace k + 1) = 0 := by
    change (2 * Real.cos s + 2) *
      ((2 * Real.cos s) ^ 3 - (2 * Real.cos s) ^ 2 - 2 * (2 * Real.cos s) + 1) = 0
    linear_combination 2 * hcos
  have h := embeddingAngle_bounds k
  have hc := Real.strictAntiOn_cos (show s ∈ Set.Icc 0 Real.pi from ⟨h.1.le, h.2.le⟩)
    (show Real.pi ∈ Set.Icc 0 Real.pi from ⟨Real.pi_pos.le, le_rfl⟩) h.2
  rw [Real.cos_pi] at hc
  exact (mul_eq_zero.mp hfac).resolve_left (by change 2 * Real.cos s + 2 ≠ 0; linarith)

private lemma embeddingTrace_distinct : Function.Injective embeddingTrace := by
  intro i j heq
  have hi := embeddingAngle_bounds i
  have hj := embeddingAngle_bounds j
  have hcos := Real.strictAntiOn_cos.injOn ⟨hi.1.le, hi.2.le⟩ ⟨hj.1.le, hj.2.le⟩
    (show Real.cos (embeddingAngle i) = Real.cos (embeddingAngle j) by
      unfold embeddingTrace at heq
      linarith)
  apply Fin.ext
  unfold embeddingAngle at hcos
  have he : ((2 * i.val + 1 : ℕ) : ℝ) = ((2 * j.val + 1 : ℕ) : ℝ) := by
    apply mul_right_cancel₀ Real.pi_ne_zero
    linarith
  exact_mod_cast (show (i.val : ℝ) = (j.val : ℝ) by push_cast at he; linarith)

private lemma embeddingTrace_compact (k : Fin 3) (hk : k ≠ 0) :
    embeddingTrace k ^ 2 < 3 := by
  have h := embeddingAngle_bounds k
  have hπ := Real.pi_pos
  have h₁ : Real.pi / 6 < embeddingAngle k := by
    fin_cases k <;> first | exact (hk rfl).elim | (norm_num [embeddingAngle] <;> linarith)
  have h₂ : embeddingAngle k < Real.pi - Real.pi / 6 := by
    fin_cases k <;> norm_num [embeddingAngle] <;> linarith
  have hU := Real.strictAntiOn_cos
    (show Real.pi / 6 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩)
    (show embeddingAngle k ∈ Set.Icc 0 Real.pi from ⟨h.1.le, h.2.le⟩) h₁
  have hL := Real.strictAntiOn_cos
    (show embeddingAngle k ∈ Set.Icc 0 Real.pi from ⟨h.1.le, h.2.le⟩)
    (show Real.pi - Real.pi / 6 ∈ Set.Icc 0 Real.pi from ⟨by linarith, by linarith⟩) h₂
  rw [Real.cos_pi_div_six] at hU
  rw [Real.cos_pi_sub, Real.cos_pi_div_six] at hL
  unfold embeddingTrace
  have hp := mul_pos (show 0 < Real.sqrt 3 - 2 * Real.cos (embeddingAngle k) by linarith)
    (show 0 < Real.sqrt 3 + 2 * Real.cos (embeddingAngle k) by linarith)
  nlinarith only [hp, Real.sq_sqrt (show 0 ≤ (3 : ℝ) by norm_num)]

open Topology
open scoped Matrix.Norms.Elementwise

private def conjugateGap (k : Fin 3) : ℂ :=
  if k = 0 then (gap : ℂ) else (Real.sqrt (3 - embeddingTrace k ^ 2) : ℂ) * Complex.I

private lemma embeddingTrace_zero : embeddingTrace 0 = triangleTrace := by
  norm_num [embeddingTrace, embeddingAngle, triangleTrace]

private lemma conjugateGap_sq (k : Fin 3) :
    conjugateGap k ^ 2 = (embeddingTrace k : ℂ) ^ 2 - 3 := by
  by_cases hk : k = 0
  · subst k
    rw [conjugateGap, if_pos rfl, embeddingTrace_zero]
    exact_mod_cast gap_sq
  · rw [conjugateGap, if_neg hk, mul_pow, Complex.I_sq]
    have h := Real.sq_sqrt (show 0 ≤ 3 - embeddingTrace k ^ 2 by
      linarith [embeddingTrace_compact k hk])
    have h' : (↑(Real.sqrt (3 - embeddingTrace k ^ 2)) : ℂ) ^ 2 =
        3 - (embeddingTrace k : ℂ) ^ 2 := by exact_mod_cast h
    rw [h']
    ring

private lemma conjugateGap_ne (k : Fin 3) : conjugateGap k ≠ 0 := by
  by_cases hk : k = 0
  · subst k
    simpa [conjugateGap] using gap_pos.ne'
  · rw [conjugateGap, if_neg hk]
    exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.2 (by
      linarith [embeddingTrace_compact k hk] : 0 < 3 - embeddingTrace k ^ 2)).ne')
      Complex.I_ne_zero

private def conjugateA : Mat₂ := !![0, -1; 1, 0]

private def conjugateLower (k : Fin 3) : ℂ :=
  ((embeddingTrace k : ℂ) - conjugateGap k) / 2

private def conjugateUpper (k : Fin 3) : ℂ :=
  ((embeddingTrace k : ℂ) + conjugateGap k) / 2

private def conjugateB (k : Fin 3) : Mat₂ :=
  !![1 / 2, -conjugateUpper k; conjugateLower k, 1 / 2]

private lemma conjugateLower_mul_upper (k : Fin 3) :
    conjugateLower k * conjugateUpper k = 3 / 4 := by
  unfold conjugateLower conjugateUpper
  linear_combination -(1 / 4 : ℂ) * conjugateGap_sq k

private lemma conjugateA_sq : conjugateA * conjugateA = -1 := by
  simp [conjugateA, Matrix.mul_fin_two, Matrix.one_fin_two]

private lemma conjugateB_sq (k : Fin 3) : conjugateB k * conjugateB k = conjugateB k - 1 := by
  unfold conjugateB
  rw [Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_comm (conjugateUpper k) (conjugateLower k),
    conjugateLower_mul_upper] <;> ring

private lemma conjugate_BA (k : Fin 3) :
    conjugateB k * conjugateA =
      -(conjugateA * conjugateB k) + conjugateA - (embeddingTrace k : ℂ) • (1 : Mat₂) := by
  unfold conjugateA conjugateB
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjugateLower, conjugateUpper] <;> ring

private lemma conjugateA_unitary : conjugateA ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [conjugateA, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply]

private lemma conjugateB_unitary (k : Fin 3) (hk : k ≠ 0) :
    conjugateB k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hstar : (starRingEnd ℂ) (conjugateLower k) = conjugateUpper k := by
    change star (conjugateLower k) = conjugateUpper k
    simp [conjugateLower, conjugateUpper, conjugateGap, hk, map_div₀, map_sub, map_mul]
  have hstar' : (starRingEnd ℂ) (conjugateUpper k) = conjugateLower k := by
    rw [← hstar]
    exact star_star _
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply,
      conjugateB, hstar, hstar', map_div₀, map_ofNat, conjugateLower_mul_upper,
      mul_comm (conjugateUpper k) (conjugateLower k)] <;> ring

private lemma unitary_entry_norm {M : Mat₂} (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (i j : Fin 2) : ‖M i j‖ ≤ 1 := by
  rw [Matrix.mem_unitaryGroup_iff] at hM
  have h := congrArg (fun m : Mat₂ => (m i i).re) hM
  change ((M * Mᴴ) i i).re = ((1 : Mat₂) i i).re at h
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h
  simp [Matrix.one_apply, Complex.mul_conj, ← Complex.sq_norm, ← Complex.ofReal_pow] at h
  fin_cases j
  · change ‖M i 0‖ ≤ 1
    have H : ‖M i 0‖ ≤ Real.sqrt 1 := Real.le_sqrt_of_sq_le (by nlinarith only [h, sq_nonneg ‖M i 1‖])
    simpa using H
  · change ‖M i 1‖ ≤ 1
    have H : ‖M i 1‖ ≤ Real.sqrt 1 := Real.le_sqrt_of_sq_le (by nlinarith only [h, sq_nonneg ‖M i 0‖])
    simpa using H

private abbrev ComplexCoefficients := Fin 4 → Fin 3 → ℂ

private def evalComplex (t : ℂ) (p : Fin 3 → ℂ) : ℂ :=
  p 0 + p 1 * t + p 2 * t ^ 2

private def conjugateForm (p : ComplexCoefficients) (k : Fin 3) : Mat₂ :=
  evalComplex (embeddingTrace k) (p 0) • (1 : Mat₂) +
    evalComplex (embeddingTrace k) (p 1) • conjugateA +
    evalComplex (embeddingTrace k) (p 2) • conjugateB k +
    evalComplex (embeddingTrace k) (p 3) • (conjugateA * conjugateB k)

private def conjugateLinear : ComplexCoefficients →ₗ[ℂ] (Fin 3 → Mat₂) where
  toFun := conjugateForm
  map_add' p q := by
    ext k i j
    simp [conjugateForm, evalComplex]
    ring
  map_smul' c p := by
    ext k i j
    simp [conjugateForm, evalComplex]
    ring

private lemma evalComplex_eq_zero (k : Fin 3) (p : ComplexCoefficients)
    (hp : conjugateForm p k = 0) (a : Fin 4) :
    evalComplex (embeddingTrace k) (p a) = 0 := by
  let t : ℂ := embeddingTrace k
  let x := evalComplex t (p 0)
  let y := evalComplex t (p 1)
  let z := evalComplex t (p 2)
  let w := evalComplex t (p 3)
  let l := conjugateLower k
  let u := conjugateUpper k
  have hAB : conjugateA * conjugateB k = !![-l, -(1 / 2); 1 / 2, -u] := by
    simp [conjugateA, conjugateB, Matrix.mul_fin_two, l, u]
  change x • (1 : Mat₂) + y • conjugateA + z • conjugateB k +
    w • (conjugateA * conjugateB k) = 0 at hp
  rw [hAB] at hp
  have h00 := congrArg (fun m : Mat₂ => m 0 0) hp
  have h01 := congrArg (fun m : Mat₂ => m 0 1) hp
  have h10 := congrArg (fun m : Mat₂ => m 1 0) hp
  have h11 := congrArg (fun m : Mat₂ => m 1 1) hp
  simp [conjugateA, conjugateB, Matrix.one_fin_two, l, u] at h00 h01 h10 h11
  have hlu : u - l ≠ 0 := by
    have h : u - l = conjugateGap k := by
      unfold u l conjugateLower conjugateUpper
      ring
    rw [h]
    exact conjugateGap_ne k
  have hw : w = 0 := (mul_eq_zero.mp (show (u - l) * w = 0 by
    dsimp only [u, l]
    linear_combination h00 - h11)).resolve_left hlu
  have hz : z = 0 := (mul_eq_zero.mp (show (u - l) * z = 0 by
    dsimp only [u, l]
    linear_combination -h01 - h10)).resolve_left hlu
  have hx : x = 0 := by simpa [hz, hw] using h00
  have hy : y = 0 := by simpa [hz, hw] using h10
  fin_cases a <;> assumption

private lemma conjugateLinear_injective : Function.Injective conjugateLinear := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h (k : Fin 3) := congrFun hp k
  ext a j
  let t (k : Fin 3) : ℂ := embeddingTrace k
  let x := p a 0
  let y := p a 1
  let z := p a 2
  have hroot (k : Fin 3) : x + y * t k + z * (t k) ^ 2 = 0 :=
    evalComplex_eq_zero k p (h k) a
  have hinj : Function.Injective t := fun i j he =>
    embeddingTrace_distinct (Complex.ofReal_injective he)
  have h0 (k : Fin 3) (hk : k ≠ 0) : y + (t k + t 0) * z = 0 :=
    (mul_eq_zero.mp (show (t k - t 0) * (y + (t k + t 0) * z) = 0 by
      linear_combination hroot k - hroot 0)).resolve_left (sub_ne_zero.mpr (hinj.ne hk))
  have hz : z = 0 :=
    (mul_eq_zero.mp (show (t 2 - t 1) * z = 0 by
      linear_combination h0 2 (by decide) - h0 1 (by decide))).resolve_left
      (sub_ne_zero.mpr (hinj.ne (by decide)))
  have hy : y = 0 := by simpa [hz] using h0 1 (by decide)
  have hx : x = 0 := by simpa [hy, hz] using hroot 0
  fin_cases j <;> assumption

private def complexCast (c : Coefficients) : ComplexCoefficients :=
  fun i j => (c i j : ℂ)

private lemma complexCast_closed : IsClosedEmbedding complexCast := by
  exact IsClosedEmbedding.piMap fun _ => IsClosedEmbedding.piMap fun _ =>
    Complex.isClosedEmbedding_intCast

private lemma conjugateForm_closed : IsClosedEmbedding (fun c => conjugateForm (complexCast c)) :=
  (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr conjugateLinear_injective)).comp complexCast_closed

private lemma finite_coefficients (R : ℝ) :
    {c : Coefficients | conjugateForm (complexCast c) ∈ Metric.closedBall 0 R}.Finite :=
  (conjugateForm_closed.isProperMap.isCompact_preimage (isCompact_closedBall 0 R)).finite_of_discrete

private def complexMatrix (g : SL2R) : Mat₂ := g.val.map Complex.ofReal

private lemma complexMatrix_injective : Function.Injective complexMatrix := by
  intro g h e
  apply Subtype.ext
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : Mat₂ => M i j) e)

private lemma complexMatrix_continuous : Continuous complexMatrix := by
  change Continuous (fun g : SL2R => Matrix.of fun i j => (g.val i j : ℂ))
  apply continuous_matrix
  intro i j
  exact Complex.continuous_ofReal.comp
    ((_root_.continuous_apply j).comp ((_root_.continuous_apply i).comp continuous_subtype_val))

private lemma complexMatrix_one : complexMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMatrix, Matrix.one_fin_two]

private lemma complexMatrix_mul (g h : SL2R) :
    complexMatrix (g * h) = complexMatrix g * complexMatrix h :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma conjugateA_zero : conjugateA = complexMatrix triangleA := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [conjugateA, complexMatrix, triangleA]

private lemma conjugateB_zero : conjugateB 0 = complexMatrix triangleB := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugateB, conjugateLower, conjugateUpper, conjugateGap, embeddingTrace_zero,
      complexMatrix, triangleB, lower, upper]

private lemma triangleA_fourth : triangleA ^ 4 = 1 := by
  rw [show 4 = 2 * 2 by decide, pow_mul, triangleA_sq, halfTurn, neg_pow_two, one_pow]

private lemma triangleB_sixth : triangleB ^ 6 = 1 := by
  rw [show 6 = 3 * 2 by decide, pow_mul, triangleB_cube, halfTurn, neg_pow_two, one_pow]

private lemma triangleSubmonoid (g : SL2R) (hg : g ∈ triangleSubgroup) :
    g ∈ Submonoid.closure ({triangleA, triangleB} : Set SL2R) := by
  let K := Submonoid.closure ({triangleA, triangleB} : Set SL2R)
  have hA : triangleA ∈ K := Submonoid.subset_closure (by simp)
  have hB : triangleB ∈ K := Submonoid.subset_closure (by simp)
  have ha : triangleA⁻¹ ∈ K := by
    have h : triangleA ^ 3 = triangleA⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa only [← pow_succ] using triangleA_fourth
    rw [← h]
    exact pow_mem hA _
  have hb : triangleB⁻¹ ∈ K := by
    have h : triangleB ^ 5 = triangleB⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      simpa only [← pow_succ] using triangleB_sixth
    rw [← h]
    exact pow_mem hB _
  have hInv : ∀ g ∈ K, g⁻¹ ∈ K := by
    intro g hg
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · exact ha
      · rw [Set.mem_singleton_iff.mp hx]
        exact hb
    | one => simpa using K.one_mem
    | mul x y hx hy ihx ihy =>
      rw [_root_.mul_inv_rev]
      exact K.mul_mem ihy ihx
  let H : Subgroup SL2R := { K with inv_mem' := fun {g} => hInv g }
  refine (show triangleSubgroup ≤ H from (Subgroup.closure_le _).mpr ?_) hg
  exact Submonoid.subset_closure

private lemma triangleWord (g : SL2R) (hg : g ∈ triangleSubgroup) :
    ∃ w : List Bool, w.foldl (fun a b => a * if b then triangleB else triangleA) 1 = g := by
  have hx := triangleSubmonoid g hg
  clear hg
  induction hx using Submonoid.closure_induction_right with
  | one => exact ⟨[], rfl⟩
  | mul_right x hx y hy ih =>
    obtain ⟨w, rfl⟩ := ih
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact ⟨w ++ [false], by simp [List.foldl_append]⟩
    · rw [Set.mem_singleton_iff.mp hy]
      exact ⟨w ++ [true], by simp [List.foldl_append]⟩

private lemma conjugateForm_word (w : List Bool) (k : Fin 3) :
    conjugateForm (complexCast (wordCoefficients w)) k =
      w.foldl (fun a b => a * if b then conjugateB k else conjugateA) 1 :=
  wordCoefficients_spec (embeddingTrace k) conjugateA (conjugateB k)
    (by exact_mod_cast embeddingTrace_cubic k) conjugateA_sq (conjugateB_sq k) (conjugate_BA k) w

private lemma foldl_complexMatrix (g : SL2R) (w : List Bool) :
    complexMatrix (w.foldl (fun a b => a * if b then triangleB else triangleA) g) =
      w.foldl (fun a b => a * if b then conjugateB 0 else conjugateA) (complexMatrix g) := by
  induction w generalizing g with
  | nil => rfl
  | cons b w ih =>
    simp only [List.foldl_cons, ih, complexMatrix_mul]
    cases b <;> simp [conjugateA_zero, conjugateB_zero]

private lemma word_unitary (w : List Bool) (k : Fin 3) (hk : k ≠ 0) :
    w.foldl (fun a b => a * if b then conjugateB k else conjugateA) 1 ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  have h (M : Mat₂) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
      w.foldl (fun a b => a * if b then conjugateB k else conjugateA) M ∈
        Matrix.unitaryGroup (Fin 2) ℂ := by
    induction w generalizing M with
    | nil => exact hM
    | cons b w ih =>
      apply ih
      apply mul_mem hM
      cases b
      · exact conjugateA_unitary
      · exact conjugateB_unitary k hk
  exact h 1 (one_mem _)

private lemma triangleSubgroup_discrete : DiscreteTopology triangleSubgroup := by
  let R : ℝ := ‖(1 : Mat₂)‖ + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg (1 : Mat₂)]
  let K := {g : triangleSubgroup | ‖complexMatrix g.val‖ ≤ R}
  have hK : K.Finite := by
    let L := {c : Coefficients | conjugateForm (complexCast c) ∈ Metric.closedBall 0 R}
    have hL : L.Finite := finite_coefficients R
    let f (c : Coefficients) : Mat₂ := conjugateForm (complexCast c) 0
    have hinj : Function.Injective (fun g : triangleSubgroup => complexMatrix g.val) :=
      complexMatrix_injective.comp Subtype.val_injective
    refine ((hL.image f).preimage hinj.injOn).subset ?_
    intro g hg
    obtain ⟨w, hw⟩ := triangleWord g.val g.property
    have h0 : conjugateForm (complexCast (wordCoefficients w)) 0 = complexMatrix g.val := by
      rw [conjugateForm_word, ← complexMatrix_one, ← foldl_complexMatrix, hw]
    refine ⟨wordCoefficients w, ?_, h0⟩
    apply (mem_closedBall_zero_iff).mpr
    apply (pi_norm_le_iff_of_nonneg (by linarith)).mpr
    intro k
    by_cases hk : k = 0
    · subst k
      rw [h0]
      exact hg
    · rw [conjugateForm_word]
      apply (Matrix.norm_le_iff (by linarith)).mpr
      intro i j
      exact (unitary_entry_norm (word_unitary w k hk) i j).trans hR
  apply discreteTopology_iff_isOpen_singleton_one.mpr
  have hF : IsClosed (K \ {1}) := (hK.subset Set.diff_subset).isClosed
  let V : Set triangleSubgroup := {g | ‖complexMatrix g.val‖ < R}
  have hV : IsOpen V :=
    isOpen_lt (complexMatrix_continuous.comp continuous_subtype_val).norm continuous_const
  have hEq : V ∩ (K \ {1})ᶜ = {1} := by
    ext g
    constructor
    · rintro ⟨hg, hn⟩
      by_contra h
      change ‖complexMatrix g.val‖ < R at hg
      exact hn ⟨le_of_lt hg, h⟩
    · rintro rfl
      exact ⟨by change ‖complexMatrix 1‖ < R; rw [complexMatrix_one]; dsimp [R]; linarith,
        fun h => h.2 rfl⟩
  rw [← hEq]
  exact hV.inter hF.isOpen_compl

private def flip (g : SL2R) : SL2R :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    rw [Matrix.det_fin_two_of, neg_mul_neg, ← Matrix.det_fin_two]
    exact det_coe g⟩

private def flipHom : SL2R →* SL2R where
  toFun := flip
  map_one' := by
    apply Subtype.ext
    change !![(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0, -(1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1;
      -(1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1] = 1
    simp [Matrix.one_fin_two]
  map_mul' g h := by
    apply Subtype.ext
    change !![(g.val * h.val) 0 0, -(g.val * h.val) 0 1;
      -(g.val * h.val) 1 0, (g.val * h.val) 1 1] =
      !![g 0 0, -g 0 1; -g 1 0, g 1 1] * !![h 0 0, -h 0 1; -h 1 0, h 1 1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma flip_mem {g : SL2R} (hg : g ∈ triangleSubgroup) : flip g ∈ triangleSubgroup := by
  change g ∈ triangleSubgroup.comap flipHom
  refine (?_ : triangleSubgroup ≤ triangleSubgroup.comap flipHom) hg
  unfold triangleSubgroup
  rw [Subgroup.closure_le]
  intro x hx
  change x ∈ ({triangleA, triangleB} : Set SL2R) at hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · change flip triangleA ∈ triangleSubgroup
    rw [show flip triangleA = triangleA⁻¹ by
      rw [SL2_inv_expl]
      rfl]
    exact triangleSubgroup.inv_mem triangleA_mem
  · rw [Set.mem_singleton_iff.mp hx]
    change flip triangleB ∈ triangleSubgroup
    rw [show flip triangleB = triangleB⁻¹ by
      rw [SL2_inv_expl]
      rfl]
    exact triangleSubgroup.inv_mem triangleB_mem

private lemma J_smul_SL (g : SL2R) (z : ℍ) :
    UpperHalfPlane.J • (g • z) = flip g • (UpperHalfPlane.J • z) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_J_smul, UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul]
  simp only [Algebra.algebraMap_self_apply, map_div₀, map_add, map_mul,
    Complex.conj_ofReal]
  change -((↑(g 0 0) * star (z : ℂ) + ↑(g 0 1)) /
    (↑(g 1 0) * star (z : ℂ) + ↑(g 1 1))) =
    (↑(g 0 0) * -star (z : ℂ) + ↑(-g 0 1)) /
    (↑(-g 1 0) * -star (z : ℂ) + ↑(g 1 1))
  simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, ← neg_add, neg_div]

private def circleRadius (s : ℝ) (z : ℍ) := (z.re - s) ^ 2 + z.im ^ 2

private lemma circleRadius_pos (s : ℝ) (z : ℍ) : 0 < circleRadius s z :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos z.im_pos)

private def circleReflect (s R : ℝ) (hR : 0 < R) (z : ℍ) : ℍ :=
  ⟨⟨s + R * (z.re - s) / circleRadius s z, R * z.im / circleRadius s z⟩,
    div_pos (mul_pos hR z.im_pos) (circleRadius_pos s z)⟩

private lemma coe_circleReflect (s R : ℝ) (hR : 0 < R) (z : ℍ) :
    (circleReflect s R hR z : ℂ) = (s : ℂ) + (R : ℂ) / (star (z : ℂ) - (s : ℂ)) := by
  apply Complex.ext
  · simp [circleReflect, circleRadius, Complex.div_re, Complex.normSq_apply, pow_two]
  · simp [circleReflect, circleRadius, Complex.div_im, Complex.normSq_apply, pow_two, neg_div]

private lemma A_reflect (z : ℍ) :
    triangleA • (UpperHalfPlane.J • z) = circleReflect 0 1 zero_lt_one z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_circleReflect]
  simp [triangleA]

private def circleCenter : ℝ := 1 / (2 * lower)

private def circleSize : ℝ := 1 / lower ^ 2

private lemma circleSize_pos : 0 < circleSize := by
  unfold circleSize
  exact div_pos one_pos (sq_pos_of_pos lower_pos)

private lemma B_reflect (z : ℍ) :
    triangleB • (UpperHalfPlane.J • z) = circleReflect circleCenter circleSize circleSize_pos z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul, coe_circleReflect]
  change (((↑(1 / 2 : ℝ)) : ℂ) * -star (z : ℂ) + (↑(-upper) : ℂ)) /
      ((↑lower : ℂ) * -star (z : ℂ) + (↑(1 / 2 : ℝ) : ℂ)) =
    (↑circleCenter : ℂ) + (↑circleSize : ℂ) / (star (z : ℂ) - (↑circleCenter : ℂ))
  have hl : (↑lower : ℂ) ≠ 0 := by exact_mod_cast lower_pos.ne'
  have hz : star (z : ℂ) - (↑circleCenter : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simpa [ne_of_gt z.im_pos] using this
  have hden : (↑lower : ℂ) * -star (z : ℂ) + (↑(1 / 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp [Complex.mul_im] at him
    exact z.im_pos.ne' (him.resolve_left lower_pos.ne')
  have hSc : circleCenter * lower = 1 / 2 := by
    unfold circleCenter
    field_simp [lower_pos.ne']
  have hRc : circleSize * lower = circleCenter / 2 + upper := by
    unfold circleSize circleCenter
    field_simp [lower_pos.ne']
    nlinarith only [lower_mul_upper]
  have hs : (↑circleCenter : ℂ) * ↑lower = 1 / 2 := by
    simpa using congrArg ((↑) : ℝ → ℂ) hSc
  have hR : (↑circleSize : ℂ) * ↑lower = ↑circleCenter / 2 + ↑upper := by
    simpa using congrArg ((↑) : ℝ → ℂ) hRc
  have hd : (↑lower : ℂ) * -star (z : ℂ) + (↑(1 / 2 : ℝ) : ℂ) =
      -(↑lower : ℂ) * (star (z : ℂ) - (↑circleCenter : ℂ)) := by
    push_cast
    linear_combination -hs
  rw [div_eq_iff hden, hd]
  push_cast
  calc
    _ = -(↑circleCenter : ℂ) * ↑lower * (star (z : ℂ) - ↑circleCenter) -
        (↑circleSize : ℂ) * ↑lower := by
      linear_combination (star (z : ℂ) - (↑circleCenter : ℂ)) * hs + hR
    _ = _ := by field_simp [hz]; ring

private def heightEnergy (d : ℝ) (z : ℍ) := (z.re ^ 2 + z.im ^ 2 + d ^ 2) / z.im

private lemma heightEnergy_J (d : ℝ) (z : ℍ) :
    heightEnergy d (UpperHalfPlane.J • z) = heightEnergy d z := by
  unfold heightEnergy
  change (((UpperHalfPlane.J • z : ℍ) : ℂ).re ^ 2 +
    ((UpperHalfPlane.J • z : ℍ) : ℂ).im ^ 2 + d ^ 2) /
    ((UpperHalfPlane.J • z : ℍ) : ℂ).im = _
  rw [UpperHalfPlane.coe_J_smul]
  simp

private lemma heightEnergy_reflect (d s R : ℝ) (hR : 0 < R) (z : ℍ) :
    heightEnergy d z - heightEnergy d (circleReflect s R hR z) =
    ((circleRadius s z - R) * (1 - (s ^ 2 + d ^ 2) / R)) / z.im := by
  unfold heightEnergy
  change (z.re ^ 2 + z.im ^ 2 + d ^ 2) / z.im -
    ((s + R * (z.re - s) / circleRadius s z) ^ 2 +
      (R * z.im / circleRadius s z) ^ 2 + d ^ 2) / (R * z.im / circleRadius s z) = _
  have hr := (circleRadius_pos s z).ne'
  have hy := z.im_pos.ne'
  field_simp
  unfold circleRadius
  ring

private lemma J_re (z : ℍ) : (UpperHalfPlane.J • z).re = -z.re := by
  change ((↑(UpperHalfPlane.J • z) : ℂ)).re = _
  rw [UpperHalfPlane.coe_J_smul]
  simp

private lemma J_im (z : ℍ) : (UpperHalfPlane.J • z).im = z.im := by
  change ((↑(UpperHalfPlane.J • z) : ℂ)).im = _
  rw [UpperHalfPlane.coe_J_smul]
  simp

private lemma J_involutive (z : ℍ) : UpperHalfPlane.J • (UpperHalfPlane.J • z) = z := by
  rw [← mul_smul, ← pow_two, UpperHalfPlane.J_sq, one_smul]

private def reflectedOrbit (z : ℍ) : Set ℍ :=
  Set.range (fun γ : triangleSubgroup => (γ : SL2R) • z) ∪
  Set.range (fun γ : triangleSubgroup => (γ : SL2R) • (UpperHalfPlane.J • z))

private lemma smul_mem_reflectedOrbit {z w : ℍ} (hw : w ∈ reflectedOrbit z)
    {g : SL2R} (hg : g ∈ triangleSubgroup) : g • w ∈ reflectedOrbit z := by
  rcases hw with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · exact Or.inl ⟨⟨g * γ, triangleSubgroup.mul_mem hg γ.property⟩, mul_smul g _ _⟩
  · exact Or.inr ⟨⟨g * γ, triangleSubgroup.mul_mem hg γ.property⟩, mul_smul g _ _⟩

private lemma J_mem_reflectedOrbit {z w : ℍ} (hw : w ∈ reflectedOrbit z) :
    UpperHalfPlane.J • w ∈ reflectedOrbit z := by
  rcases hw with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · exact Or.inr ⟨⟨flip γ, flip_mem γ.property⟩, (J_smul_SL _ _).symm⟩
  · exact Or.inl ⟨⟨flip γ, flip_mem γ.property⟩, by rw [J_smul_SL, J_involutive]⟩

private lemma finite_orbit_inter [DiscreteTopology triangleSubgroup]
    (z : ℍ) {K : Set ℍ} (hK : IsCompact K) :
    (Set.range (fun γ : triangleSubgroup => (γ : SL2R) • z) ∩ K).Finite := by
  have hf : {γ : triangleSubgroup | (γ : SL2R) • z ∈ K}.Finite := by
    change {γ : triangleSubgroup | γ • z ∈ K}.Finite
    simpa [Set.image_singleton, Set.singleton_inter_nonempty] using
      (finite_disjoint_inter_image (Γ := triangleSubgroup) (T := ℍ) (K := {z})
        isCompact_singleton hK)
  refine (hf.image (fun γ : triangleSubgroup => (γ : SL2R) • z)).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, hγ⟩
  exact ⟨γ, hγ, rfl⟩

-- Discreteness lets us minimize the reflection energy on each orbit.
private lemma exists_min_heightEnergy [DiscreteTopology triangleSubgroup]
    (d : ℝ) (hd : 0 < d) (z : ℍ) :
    ∃ w ∈ reflectedOrbit z, w.re ≤ 0 ∧ ∀ v ∈ reflectedOrbit z,
      heightEnergy d w ≤ heightEnergy d v := by
  let p : ℍ := ⟨⟨0, d⟩, hd⟩
  let K := Metric.closedBall p (dist z p)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hf : (reflectedOrbit z ∩ K).Finite := by
    rw [reflectedOrbit, Set.union_inter_distrib_right]
    exact (finite_orbit_inter z hK).union (finite_orbit_inter (UpperHalfPlane.J • z) hK)
  have hz : z ∈ reflectedOrbit z := Or.inl ⟨1, one_smul SL2R z⟩
  have hzK : z ∈ K := Metric.mem_closedBall.mpr le_rfl
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image _ (dist · p) hf ⟨z, hz, hzK⟩
  have hmin' : ∀ v ∈ reflectedOrbit z, heightEnergy d w ≤ heightEnergy d v := by
    intro v hv
    have hle : dist w p ≤ dist v p := by
      by_cases hvK : v ∈ K
      · exact hmin v ⟨hv, hvK⟩
      · exact le_trans hw.2 (le_of_lt (lt_of_not_ge hvK))
    have hc : Real.cosh (dist w p) ≤ Real.cosh (dist v p) :=
      Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg dist_nonneg] using hle)
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at hc
    change ((w.re - 0) ^ 2 + w.im ^ 2 + d ^ 2) / (2 * w.im * d) ≤
      ((v.re - 0) ^ 2 + v.im ^ 2 + d ^ 2) / (2 * v.im * d) at hc
    simp only [sub_zero] at hc
    rw [show 2 * w.im * d = w.im * (2 * d) by ring,
      show 2 * v.im * d = v.im * (2 * d) by ring] at hc
    apply (div_le_div_iff_of_pos_right (show 0 < 2 * d by positivity)).mp
    simpa only [heightEnergy, div_div] using hc
  by_cases h : w.re ≤ 0
  · exact ⟨w, hw.1, h, hmin'⟩
  · refine ⟨UpperHalfPlane.J • w, J_mem_reflectedOrbit hw.1, ?_, ?_⟩
    · rw [J_re]
      linarith
    · simpa only [heightEnergy_J] using hmin'

private lemma exists_triangle_representative [DiscreteTopology triangleSubgroup] (z : ℍ) :
    ∃ w ∈ reflectedOrbit z, w.re ≤ 0 ∧ 1 ≤ circleRadius 0 w ∧
      lower * circleRadius 0 w - w.re ≤ upper := by
  let D := (1 + upper / lower) / 2
  have hD₁ : 1 < D := by
    dsimp [D]
    linarith [(lt_div_iff₀ lower_pos).2 (by simpa using lower_lt_upper : 1 * lower < upper)]
  have hD₂ : D < upper / lower := by dsimp [D] at hD₁ ⊢; linarith
  let d := Real.sqrt D
  have hd : 0 < d := Real.sqrt_pos.2 (by linarith)
  have hd_sq : d ^ 2 = D := Real.sq_sqrt (by linarith)
  obtain ⟨w, hw, hx, hmin⟩ := exists_min_heightEnergy d hd z
  have hA := hmin _ (smul_mem_reflectedOrbit (J_mem_reflectedOrbit hw) triangleA_mem)
  rw [A_reflect, ← sub_nonpos, heightEnergy_reflect] at hA
  have hUnit : 1 ≤ circleRadius 0 w := by
    have h := (div_le_iff₀ w.im_pos).mp hA
    rw [zero_mul] at h
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, div_one, hd_sq] at h
    exact le_of_not_gt fun contra => (not_lt_of_ge h) (mul_pos_of_neg_of_neg
      (sub_neg.mpr contra) (sub_neg.mpr hD₁))
  have hB := hmin _ (smul_mem_reflectedOrbit (J_mem_reflectedOrbit hw) triangleB_mem)
  rw [B_reflect, ← sub_nonpos, heightEnergy_reflect] at hB
  have hCenter : circleSize - circleCenter ^ 2 = upper / lower := by
    unfold circleSize circleCenter
    field_simp [lower_pos.ne']
    nlinarith only [lower_mul_upper]
  have hFactor : 0 < 1 - (circleCenter ^ 2 + d ^ 2) / circleSize := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ circleSize_pos, one_mul, hd_sq]
    linarith
  have hInside : circleRadius circleCenter w ≤ circleSize := by
    have h := (div_le_iff₀ w.im_pos).mp hB
    rw [zero_mul] at h
    exact le_of_not_gt fun contra => (not_lt_of_ge h) (mul_pos (sub_pos.mpr contra) hFactor)
  have hScale : lower * (circleRadius circleCenter w - circleCenter ^ 2) =
      lower * circleRadius 0 w - w.re := by
    unfold circleRadius circleCenter
    field_simp [lower_pos.ne']
    ring
  refine ⟨w, hw, hx, hUnit, ?_⟩
  rw [← hScale]
  calc
    _ ≤ lower * (circleSize - circleCenter ^ 2) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hInside _) lower_pos.le
    _ = upper := by rw [hCenter]; field_simp [lower_pos.ne']

private lemma triangleSubgroup_compact [DiscreteTopology triangleSubgroup] :
    CompactSpace (SL2R ⧸ triangleSubgroup) := by
  let δ := Real.sqrt (1 - gap ^ 2)
  let M := Real.sqrt (upper / lower)
  have hgap : 0 < 1 - gap ^ 2 := by
    have h := mul_pos (sub_pos.mpr gap_lt_one) (show 0 < 1 + gap by linarith [gap_pos])
    nlinarith only [h]
  have hδ : 0 < δ := Real.sqrt_pos.2 hgap
  let K₀ := Metric.closedBall (0 : ℂ) M ∩ Complex.im ⁻¹' Set.Ici δ
  let K := ((↑) : ℍ → ℂ) ⁻¹' K₀
  have hK₀ : IsCompact K₀ :=
    (isCompact_closedBall _ _).inter_right (isClosed_Ici.preimage Complex.continuous_im)
  have hK : IsCompact K := by
    refine UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_preimage' hK₀ ?_
    intro v hv
    exact ⟨⟨v, lt_of_lt_of_le hδ hv.2⟩, rfl⟩
  have hJ : ∀ {w : ℍ}, w ∈ K → UpperHalfPlane.J • w ∈ K := by
    intro w hw
    change dist (w : ℂ) 0 ≤ M ∧ δ ≤ w.im at hw
    change dist ((UpperHalfPlane.J • w : ℍ) : ℂ) 0 ≤ M ∧ δ ≤ (UpperHalfPlane.J • w).im
    rw [J_im, UpperHalfPlane.coe_J_smul]
    simp only [dist_zero_right, norm_neg]
    change ‖star (w : ℂ)‖ ≤ M ∧ δ ≤ w.im
    simpa only [dist_zero_right, norm_star] using hw
  apply compactQuotientOfOrbit triangleSubgroup K hK
  intro z
  obtain ⟨w, hw, hx, hR, hB⟩ := exists_triangle_representative z
  have hdiff : upper - lower = gap := by unfold lower upper; ring
  have hleft : -gap ≤ w.re := by
    linarith [mul_le_mul_of_nonneg_left hR lower_pos.le]
  have hxsq : w.re ^ 2 ≤ gap ^ 2 := by
    have h := mul_nonneg (show 0 ≤ gap + w.re by linarith)
      (show 0 ≤ gap - w.re by linarith [gap_pos])
    nlinarith only [h]
  have hnorm : ‖(w : ℂ)‖ ^ 2 = circleRadius 0 w := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [circleRadius, sub_zero, pow_two]
    rfl
  have hwK : w ∈ K := by
    change dist (w : ℂ) 0 ≤ M ∧ δ ≤ w.im
    rw [dist_zero_right]
    constructor
    · apply Real.le_sqrt_of_sq_le
      rw [hnorm, le_div_iff₀ lower_pos]
      linarith
    · apply (Real.sqrt_le_left w.im_pos.le).mpr
      simp only [circleRadius, sub_zero] at hR
      linarith
  rcases hw with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
  · exact ⟨γ, hwK⟩
  · have h := hJ hwK
    rw [J_smul_SL, J_involutive] at h
    exact ⟨⟨flip γ, flip_mem γ.property⟩, h⟩

section

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) [DiscreteTopology Γ]

private theorem quotientCover :
    IsQuotientCoveringMap (QuotientGroup.mk (s := Γ)) Γ.op :=
  Γ.isQuotientCoveringMap (isDiscrete_iff_discreteTopology.mpr inferInstance)

private def baseLift :
    (QuotientGroup.mk (s := Γ)) ⁻¹' {QuotientGroup.mk (s := Γ) (1 : G)} :=
  ⟨1, rfl⟩

private noncomputable def quotientMonodromy :
    FundamentalGroup (G ⧸ Γ) (QuotientGroup.mk (1 : G)) →* Γ.opᵐᵒᵖ :=
  (quotientCover Γ).fundamentalGroupToMulOpposite (baseLift Γ)

private lemma quotientMonodromy_ker :
    (quotientMonodromy Γ).ker =
      (FundamentalGroup.mapOfEq ⟨QuotientGroup.mk (s := Γ), continuous_quotient_mk'⟩
        (rfl : QuotientGroup.mk (s := Γ) (1 : G) = QuotientGroup.mk (1 : G))).range := by
  rw [quotientMonodromy, (quotientCover Γ).ker_fundamentalGroupToMulOpposite,
    (quotientCover Γ).ker_monodromyPerm (baseLift Γ)]
  rfl

private noncomputable def projectedPath {g : G} (hg : g ∈ Γ) (p : Path (1 : G) g) :
    Path (QuotientGroup.mk (s := Γ) (1 : G)) (QuotientGroup.mk (s := Γ) (1 : G)) :=
  (p.map (quotientCover Γ).continuous).cast rfl (by
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, inv_one, one_mul]
    exact hg)

private lemma quotientMonodromy_projectedPath {g : G} (hg : g ∈ Γ) (p : Path (1 : G) g) :
    quotientMonodromy Γ (.fromPath (Path.Homotopic.Quotient.mk (projectedPath Γ hg p))) =
      MulOpposite.op (⟨MulOpposite.op g, hg⟩ : Γ.op) := by
  rw [quotientMonodromy, (quotientCover Γ).fundamentalGroupToMulOpposite_apply_eq_Iff]
  change (1 : G) * g = _
  rw [one_mul]
  let ey : (QuotientGroup.mk (s := Γ)) ⁻¹' {QuotientGroup.mk (s := Γ) (1 : G)} :=
    ⟨g, by
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, mul_one]
      exact Γ.inv_mem hg⟩
  have he := (quotientCover Γ).isCoveringMap.monodromy_eq_of_map_eq
    (ex := baseLift Γ) (ey := ey) (γ := (Path.Homotopic.Quotient.mk (projectedPath Γ hg p)))
    (⟦p⟧ : Path.Homotopic.Quotient (1 : G) g) (by
      change Path.Homotopic.Quotient.mk (p.map (quotientCover Γ).continuous) =
        Path.Homotopic.Quotient.mk ((projectedPath Γ hg p).cast (baseLift Γ).2 ey.2)
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      rfl)
  exact (congrArg Subtype.val he).symm

end

open Topology

private lemma rotation_one : rotation 1 = 1 := by
  apply Subtype.ext
  simp [rotation, Matrix.one_fin_two]

private def rotationHom : Circle →* SL2R where
  toFun := rotation
  map_one' := rotation_one
  map_mul' u v := by
    apply Subtype.ext
    rw [coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;> ring

private lemma rotation_quarter : rotation (Circle.exp (Real.pi / 2)) = triangleA := by
  apply Subtype.ext
  have he : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [rotation, triangleA, he]

private def lineAngle (r : ℝ) : Path (0 : ℝ) r where
  toFun t := r * (t : ℝ)
  continuous_toFun := continuous_const.mul continuous_subtype_val
  source' := by simp
  target' := by simp

private lemma lineAngle_apply (r : ℝ) (t : unitInterval) :
    lineAngle r t = r * (t : ℝ) := rfl

private def windingEnd (n : ℤ) : AddSubgroup.zmultiples (2 * Real.pi) :=
  ⟨n * (2 * Real.pi), ⟨n, zsmul_eq_mul _ n⟩⟩

private def circleLoop (n : ℤ) : Path (1 : Circle) 1 :=
  ((lineAngle (n * (2 * Real.pi))).map Circle.exp.continuous).cast
    Circle.exp_zero.symm (Circle.exp_int_mul_two_pi n).symm

private def circleWinding :
    FundamentalGroup Circle (1 : Circle) ≃*
      (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ :=
  Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv ⟨0, Circle.exp_zero⟩

private lemma circleWinding_loop (n : ℤ) :
    circleWinding (.fromPath (Path.Homotopic.Quotient.mk (circleLoop n))) =
      MulOpposite.op (Multiplicative.ofAdd (windingEnd n)) := by
  change Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    ⟨0, Circle.exp_zero⟩ (.fromPath (Path.Homotopic.Quotient.mk (circleLoop n))) = _
  rw [Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  simp only [MulOpposite.unop_op, ofAdd_smul]
  first
  | change (n : ℝ) * (2 * Real.pi) + 0 = _
    rw [add_zero]
  | change (0 : ℝ) + (n : ℝ) * (2 * Real.pi) = _
    rw [zero_add]
  let ey : Circle.exp ⁻¹' {1} := ⟨n * (2 * Real.pi), Circle.exp_int_mul_two_pi n⟩
  have h := Circle.isCoveringMap_exp.monodromy_eq_of_map_eq
    (ex := ⟨0, Circle.exp_zero⟩) (ey := ey) (γ := (Path.Homotopic.Quotient.mk (circleLoop n)))
    ((Path.Homotopic.Quotient.mk (lineAngle (n * (2 * Real.pi)))) : Path.Homotopic.Quotient (0 : ℝ) ey.val) (by
      change Path.Homotopic.Quotient.mk ((lineAngle _).map Circle.exp.continuous) =
        Path.Homotopic.Quotient.mk ((circleLoop n).cast _ _)
      apply congrArg Path.Homotopic.Quotient.mk
      ext t
      rfl)
  exact (congrArg Subtype.val h).symm

private def circleGenerator : FundamentalGroup Circle (1 : Circle) :=
  .fromPath (Path.Homotopic.Quotient.mk (circleLoop 1))

private lemma circleLoop_zpow (n : ℤ) :
    (.fromPath (Path.Homotopic.Quotient.mk (circleLoop n)) : FundamentalGroup Circle (1 : Circle)) = circleGenerator ^ n := by
  apply circleWinding.injective
  rw [map_zpow, circleWinding_loop, circleGenerator, circleWinding_loop]
  rw [← MulOpposite.unop_injective.eq_iff, MulOpposite.unop_op, MulOpposite.unop_zpow,
    MulOpposite.unop_op]
  change windingEnd n = n • windingEnd 1
  apply Subtype.ext
  simp [windingEnd, zsmul_eq_mul]

private lemma circleGenerator_zpowers (g : FundamentalGroup Circle (1 : Circle)) :
    ∃ n : ℤ, g = circleGenerator ^ n := by
  obtain ⟨n, hn⟩ := (Multiplicative.toAdd (circleWinding g).unop).property
  have he : circleWinding g = MulOpposite.op (Multiplicative.ofAdd (windingEnd n)) := by
    apply MulOpposite.unop_injective
    change Multiplicative.toAdd (circleWinding g).unop = windingEnd n
    apply Subtype.ext
    exact hn.symm.trans (zsmul_eq_mul _ n)
  rw [← circleWinding_loop] at he
  exact ⟨n, (circleWinding.injective he).trans (circleLoop_zpow n)⟩

private abbrev TriangleSpace := SL2R ⧸ triangleSubgroup
private abbrev triangleBase : TriangleSpace := QuotientGroup.mk (1 : SL2R)

private def triangleProjection : C(SL2R, TriangleSpace) :=
  ⟨QuotientGroup.mk, continuous_quotient_mk'⟩

-- Changing the angle by a full turn in the domain multiplies the rotation
-- by a power of the quarter turn, so the coset is unchanged.
private def quarterReal : C(ℝ, TriangleSpace) :=
  ⟨fun t => triangleProjection (rotation (Circle.exp (t / 4))),
    triangleProjection.continuous.comp (continuous_rotation.comp
      (Circle.exp.continuous.comp (continuous_id.div_const 4)))⟩

private lemma quarterReal_factors : Function.FactorsThrough quarterReal Circle.exp := by
  intro x y h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hdiv : x / 4 = y / 4 + (m : ℝ) * (Real.pi / 2) := by rw [hm]; ring
  change QuotientGroup.mk (rotation (Circle.exp (x / 4))) =
    QuotientGroup.mk (rotation (Circle.exp (y / 4)))
  rw [hdiv, Circle.exp_add, Circle.exp_intCast_mul]
  change QuotientGroup.mk (rotationHom (Circle.exp (y / 4) * (Circle.exp (Real.pi / 2)) ^ m)) =
    QuotientGroup.mk (rotation (Circle.exp (y / 4)))
  rw [map_mul, map_zpow]
  change QuotientGroup.mk (rotation (Circle.exp (y / 4)) * rotation (Circle.exp (Real.pi / 2)) ^ m) =
    QuotientGroup.mk (rotation (Circle.exp (y / 4)))
  rw [rotation_quarter]
  apply Quotient.sound'
  rw [QuotientGroup.leftRel_apply, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact triangleSubgroup.inv_mem (triangleSubgroup.zpow_mem triangleA_mem m)

private def quarterMap : C(Circle, TriangleSpace) :=
  (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).lift
    quarterReal quarterReal_factors

private lemma quarterMap_exp (t : ℝ) : quarterMap (Circle.exp t) = quarterReal t :=
  ContinuousMap.congr_fun
    ((Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).lift_comp
      quarterReal quarterReal_factors) t

private lemma quarterMap_one : quarterMap 1 = triangleBase := by
  rw [← Circle.exp_zero, quarterMap_exp]
  change triangleProjection (rotation (Circle.exp (0 / 4))) = _
  rw [zero_div, Circle.exp_zero, rotation_one]
  rfl

private def quarterLift :
    FundamentalGroup TriangleSpace triangleBase :=
  FundamentalGroup.mapOfEq quarterMap quarterMap_one circleGenerator

private lemma quarterMap_pow (u : Circle) : quarterMap (u ^ 4) = triangleProjection (rotation u) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  rw [← show Circle.exp (4 * t) = Circle.exp t ^ 4 by
    simpa using Circle.exp_natCast_mul t 4, quarterMap_exp]
  change triangleProjection (rotation (Circle.exp ((4 * t) / 4))) = _
  rw [show (4 * t) / 4 = t by ring]

private lemma fundamentalMap_mk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (p : Path x x) :
    FundamentalGroup.mapOfEq f h (.fromPath (Path.Homotopic.Quotient.mk p)) =
      .fromPath (Path.Homotopic.Quotient.mk ((p.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

private lemma quarterLift_monodromy [DiscreteTopology triangleSubgroup] :
    quotientMonodromy triangleSubgroup quarterLift =
      MulOpposite.op (⟨MulOpposite.op triangleA, triangleA_mem⟩ : triangleSubgroup.op) := by
  let p : Path (1 : SL2R) triangleA :=
    (((lineAngle (Real.pi / 2)).map Circle.exp.continuous).map continuous_rotation).cast
      (by rw [Circle.exp_zero, rotation_one]) rotation_quarter.symm
  rw [← quotientMonodromy_projectedPath triangleSubgroup triangleA_mem p]
  congr 1
  unfold quarterLift circleGenerator
  rw [fundamentalMap_mk]
  apply congrArg Path.Homotopic.Quotient.mk
  ext1
  funext t
  simp only [circleLoop, projectedPath, p, Path.cast_coe, Path.map_coe, Function.comp_apply]
  simp only [lineAngle_apply, Int.cast_one]
  rw [quarterMap_exp]
  change triangleProjection (rotation (Circle.exp (1 * (2 * Real.pi) * (t : ℝ) / 4))) = _
  rw [show 1 * (2 * Real.pi) * (t : ℝ) / 4 = Real.pi / 2 * (t : ℝ) by ring]
  rfl

private def circleFourth : C(Circle, Circle) :=
  ⟨fun u => u ^ 4, continuous_id.pow 4⟩

private lemma circleFourth_apply (u : Circle) : circleFourth u = u ^ 4 := rfl

private lemma circleFourth_one : circleFourth 1 = 1 := one_pow 4

private lemma circleFourth_generator :
    FundamentalGroup.mapOfEq circleFourth circleFourth_one circleGenerator = circleGenerator ^ 4 := by
  rw [show circleGenerator ^ (4 : ℕ) = circleGenerator ^ (4 : ℤ) by norm_num,
    ← circleLoop_zpow]
  unfold circleGenerator
  rw [fundamentalMap_mk]
  apply congrArg Path.Homotopic.Quotient.mk
  ext1
  funext t
  simp only [circleLoop, Path.cast_coe, Path.map_coe, Function.comp_apply]
  simp only [lineAngle_apply, circleFourth_apply, Int.cast_one, Int.cast_ofNat]
  rw [← show Circle.exp (4 * (1 * (2 * Real.pi) * (t : ℝ))) =
      (Circle.exp (1 * (2 * Real.pi) * (t : ℝ))) ^ 4 by
    simpa using Circle.exp_natCast_mul (1 * (2 * Real.pi) * (t : ℝ)) 4]
  congr 1
  ring

private lemma sl2Homeomorph_one : sl2Homeomorph (1 : SL2R) = (UpperHalfPlane.I, 1) := by
  apply sl2Homeomorph.symm.injective
  rw [Homeomorph.symm_apply_apply]
  change 1 = UpperHalfPlane.I.toSL2R * rotation 1
  rw [rotation_one, mul_one]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [UpperHalfPlane.toSL2R, Matrix.one_fin_two]

private def triangleProductProjection : C(ℍ × Circle, TriangleSpace) :=
  triangleProjection.comp ⟨sl2Homeomorph.symm, sl2Homeomorph.symm.continuous⟩

private lemma triangleProductProjection_apply (z : ℍ) (u : Circle) :
    triangleProductProjection (z, u) = triangleProjection (z.toSL2R * rotation u) := rfl

private lemma triangleProductProjection_base :
    triangleProductProjection (UpperHalfPlane.I, 1) = triangleBase := by
  change triangleProjection (sl2Homeomorph.symm (UpperHalfPlane.I, 1)) = _
  rw [← sl2Homeomorph_one, Homeomorph.symm_apply_apply]
  rfl

private lemma triangleProductProjection_path (p : Path (1 : Circle) 1) :
    (((Path.refl UpperHalfPlane.I).prod p).map triangleProductProjection.continuous).cast
        triangleProductProjection_base.symm triangleProductProjection_base.symm =
      (((p.map circleFourth.continuous).cast circleFourth_one.symm circleFourth_one.symm).map
        quarterMap.continuous).cast quarterMap_one.symm quarterMap_one.symm := by
  have hI : UpperHalfPlane.I.toSL2R = 1 := by
    have h := congrArg sl2Homeomorph.symm sl2Homeomorph_one
    rw [Homeomorph.symm_apply_apply] at h
    change (1 : SL2R) = UpperHalfPlane.I.toSL2R * rotation 1 at h
    rw [rotation_one, mul_one] at h
    exact h.symm
  ext1
  funext t
  calc
    _ = triangleProductProjection (UpperHalfPlane.I, p t) := rfl
    _ = quarterMap ((p t) ^ 4) := by
      rw [triangleProductProjection_apply, hI, one_mul, quarterMap_pow]
    _ = _ := rfl

private lemma sl2Projected_zpower (p : Path (1 : SL2R) 1) :
    FundamentalGroup.mapOfEq triangleProjection rfl (.fromPath (Path.Homotopic.Quotient.mk (p))) ∈
      Subgroup.zpowers (quarterLift ^ 4) := by
  let e : C(SL2R, ℍ × Circle) := ⟨sl2Homeomorph, sl2Homeomorph.continuous⟩
  let pH : Path UpperHalfPlane.I UpperHalfPlane.I :=
    (p.map (continuous_fst.comp e.continuous)).cast
      (congrArg Prod.fst sl2Homeomorph_one).symm (congrArg Prod.fst sl2Homeomorph_one).symm
  let pC : Path (1 : Circle) 1 :=
    (p.map (continuous_snd.comp e.continuous)).cast
      (congrArg Prod.snd sl2Homeomorph_one).symm (congrArg Prod.snd sl2Homeomorph_one).symm
  have hMap : (((pH.prod pC).map triangleProductProjection.continuous).cast
        triangleProductProjection_base.symm triangleProductProjection_base.symm) =
      p.map triangleProjection.continuous := by
    ext t
    change triangleProjection (sl2Homeomorph.symm (sl2Homeomorph (p t))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  have hHom : Path.Homotopic (pH.prod pC) ((Path.refl UpperHalfPlane.I).prod pC) := by
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic pH (Path.refl UpperHalfPlane.I)
    exact ⟨Path.Homotopic.prodHomotopy H (Path.Homotopy.refl pC)⟩
  have hProj :
      FundamentalGroup.mapOfEq triangleProjection rfl (.fromPath (Path.Homotopic.Quotient.mk (p))) =
        FundamentalGroup.mapOfEq quarterMap quarterMap_one
          (FundamentalGroup.mapOfEq circleFourth circleFourth_one (.fromPath (Path.Homotopic.Quotient.mk (pC)))) := by
    simp only [fundamentalMap_mk]
    have hq : Path.Homotopic.Quotient.mk (pH.prod pC) =
        Path.Homotopic.Quotient.mk ((Path.refl UpperHalfPlane.I).prod pC) :=
      Quotient.sound hHom
    have h := congrArg (fun k : Path.Homotopic.Quotient (UpperHalfPlane.I, (1 : Circle))
        (UpperHalfPlane.I, (1 : Circle)) => (k.map triangleProductProjection).cast
          triangleProductProjection_base.symm triangleProductProjection_base.symm)
      hq
    simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast] at h
    rw [hMap, triangleProductProjection_path] at h
    exact h
  obtain ⟨n, hn⟩ := circleGenerator_zpowers (.fromPath (Path.Homotopic.Quotient.mk (pC)))
  rw [hProj, hn, map_zpow, map_zpow, circleFourth_generator, map_pow]
  exact ⟨n, rfl⟩

private def subgroupDoubleOpposite (Γ : Subgroup SL2R) : Γ ≃* Γ.opᵐᵒᵖ where
  toFun g := MulOpposite.op ⟨MulOpposite.op g.val, g.property⟩
  invFun g := ⟨g.unop.val.unop, g.unop.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def triangleEndpoint [DiscreteTopology triangleSubgroup] :
    FundamentalGroup TriangleSpace triangleBase →* SL2R :=
  triangleSubgroup.subtype.comp ((subgroupDoubleOpposite triangleSubgroup).symm.toMonoidHom.comp
    (quotientMonodromy triangleSubgroup))

private lemma triangleEndpoint_mem [DiscreteTopology triangleSubgroup]
    (g : FundamentalGroup TriangleSpace triangleBase) :
    triangleEndpoint g ∈ triangleSubgroup :=
  ((subgroupDoubleOpposite triangleSubgroup).symm (quotientMonodromy triangleSubgroup g)).property

private lemma triangleEndpoint_path [DiscreteTopology triangleSubgroup]
    {g : SL2R} (hg : g ∈ triangleSubgroup) (p : Path 1 g) :
    triangleEndpoint (.fromPath (Path.Homotopic.Quotient.mk (projectedPath triangleSubgroup hg p))) = g := by
  simp only [triangleEndpoint, MonoidHom.comp_apply]
  rw [quotientMonodromy_projectedPath]
  rfl

private lemma triangleEndpoint_a [DiscreteTopology triangleSubgroup] :
    triangleEndpoint quarterLift = triangleA := by
  simp only [triangleEndpoint, MonoidHom.comp_apply, quarterLift_monodromy]
  rfl

private lemma triangleEndpoint_ker [DiscreteTopology triangleSubgroup] :
    triangleEndpoint.ker = Subgroup.zpowers (quarterLift ^ 4) := by
  have h : triangleEndpoint.ker = (quotientMonodromy triangleSubgroup).ker := by
    ext g
    simp only [MonoidHom.mem_ker, triangleEndpoint, MonoidHom.comp_apply]
    change (((subgroupDoubleOpposite triangleSubgroup).symm
      (quotientMonodromy triangleSubgroup g)).val = ((1 : triangleSubgroup).val)) ↔ _
    rw [Subtype.val_injective.eq_iff, ← map_one (subgroupDoubleOpposite triangleSubgroup).symm,
      (subgroupDoubleOpposite triangleSubgroup).symm.injective.eq_iff]
  apply le_antisymm
  · intro g hg
    rw [h, quotientMonodromy_ker] at hg
    obtain ⟨p, rfl⟩ := hg
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    exact sl2Projected_zpower p
  · rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, triangleEndpoint_a]
    exact triangleA_fourth

private lemma triangle_lift_relations [DiscreteTopology triangleSubgroup] :
    ∃ a b : FundamentalGroup TriangleSpace triangleBase, ∃ m n : ℤ,
      b ^ 6 = (a ^ 4) ^ m ∧ (a * b) ^ 7 = (a ^ 4) ^ n ∧ Subgroup.closure {a, b} = ⊤ := by
  letI := sl2PathConnected
  let a := quarterLift
  let b : FundamentalGroup TriangleSpace triangleBase := .fromPath
    (Path.Homotopic.Quotient.mk (projectedPath triangleSubgroup triangleB_mem (PathConnectedSpace.somePath 1 triangleB)))
  have ha : triangleEndpoint a = triangleA := triangleEndpoint_a
  have hb : triangleEndpoint b = triangleB :=
    triangleEndpoint_path triangleB_mem (PathConnectedSpace.somePath 1 triangleB)
  have h₁ : b ^ 6 ∈ Subgroup.zpowers (a ^ 4) := by
    rw [← triangleEndpoint_ker, MonoidHom.mem_ker, map_pow, hb, triangleB_sixth]
  have h₂ : (a * b) ^ 7 ∈ Subgroup.zpowers (a ^ 4) := by
    rw [← triangleEndpoint_ker, MonoidHom.mem_ker, map_pow, map_mul, ha, hb, triangleAB_seventh]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h₁
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h₂
  refine ⟨a, b, m, n, hm.symm, hn.symm, ?_⟩
  let H := Subgroup.closure ({a, b} : Set (FundamentalGroup TriangleSpace triangleBase))
  have hmap : H.map triangleEndpoint = triangleSubgroup := by
    change (Subgroup.closure {a, b}).map triangleEndpoint = _
    rw [MonoidHom.map_closure, Set.image_pair, ha, hb]
    rfl
  apply top_unique
  intro g _
  have hg : triangleEndpoint g ∈ H.map triangleEndpoint :=
    hmap.symm ▸ triangleEndpoint_mem g
  obtain ⟨k, hk, he⟩ := hg
  have hkg : k⁻¹ * g ∈ triangleEndpoint.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [triangleEndpoint_ker] at hkg
  have hpower : Subgroup.zpowers (quarterLift ^ 4) ≤ H := by
    apply (Subgroup.zpowers_le).mpr
    exact H.pow_mem (Subgroup.subset_closure (by simp [a])) 4
  simpa only [mul_inv_cancel_left] using H.mul_mem hk (hpower hkg)

end

private theorem triangleLattice :
    ∃ Γ : Subgroup SL2R, DiscreteTopology Γ ∧ CompactSpace (SL2R ⧸ Γ) ∧
      PathConnectedSpace (SL2R ⧸ Γ) ∧
      ∃ a b : FundamentalGroup (SL2R ⧸ Γ) (QuotientGroup.mk (1 : SL2R)), ∃ m n : ℤ,
        b ^ 6 = (a ^ 4) ^ m ∧ (a * b) ^ 7 = (a ^ 4) ^ n ∧
          Subgroup.closure {a, b} = ⊤ := by
  letI := triangleSubgroup_discrete
  letI := sl2PathConnected
  have hp : PathConnectedSpace (SL2R ⧸ triangleSubgroup) :=
    QuotientGroup.mk_surjective.pathConnectedSpace continuous_quotient_mk'
  exact ⟨triangleSubgroup, triangleSubgroup_discrete, triangleSubgroup_compact, hp,
    triangle_lift_relations⟩

end Geometry

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial
open unitInterval

private theorem triangleImageFinite {G M : Type*} [Group G] [AddCommGroup M]
    (a b : G) (m n : ℤ) (hb : b ^ 6 = (a ^ 4) ^ m) (hab : (a * b) ^ 7 = (a ^ 4) ^ n)
    (hgen : Subgroup.closure {a, b} = ⊤)
    (f : G → M) (hf : ∀ x y, f (x * y) = f x + f y) : (Set.range f).Finite := by
  let F : G →* Multiplicative M :=
    { toFun := f
      map_one' := by
        have h := hf 1 1
        rw [one_mul] at h
        change f 1 = 0
        exact add_left_cancel (h.symm.trans (add_zero _).symm)
      map_mul' := hf }
  have hB : (6 : ℤ) • f b = m • ((4 : ℤ) • f a) := by
    have h := congrArg (fun g => Multiplicative.toAdd (F g)) hb
    simp only [map_pow, map_zpow] at h
    change (6 : ℕ) • f b = m • ((4 : ℕ) • f a) at h
    change (↑(6 : ℕ) : ℤ) • f b = m • ((↑(4 : ℕ) : ℤ) • f a)
    simpa only [natCast_zsmul] using h
  have hAB : (7 : ℤ) • (f a + f b) = n • ((4 : ℤ) • f a) := by
    have h := congrArg (fun g => Multiplicative.toAdd (F g)) hab
    simp only [map_pow, map_zpow] at h
    change (7 : ℕ) • f (a * b) = n • ((4 : ℕ) • f a) at h
    rw [hf] at h
    change (↑(7 : ℕ) : ℤ) • (f a + f b) = n • ((↑(4 : ℕ) : ℤ) • f a)
    simpa only [natCast_zsmul] using h
  -- The determinant is congruent to 2 modulo 4 for all lift exponents.
  let d : ℤ := 42 + 28 * m - 24 * n
  have hd : d ≠ 0 := by
    dsimp [d]
    omega
  have ha₀ : d • f a = 0 := by
    calc
      d • f a =
          (6 : ℤ) • ((7 : ℤ) • (f a + f b) - n • ((4 : ℤ) • f a)) -
          (7 : ℤ) • ((6 : ℤ) • f b - m • ((4 : ℤ) • f a)) := by
            dsimp [d]
            module
      _ = 0 := by simp [hAB, hB]
  have hb₀ : (d * 6) • f b = 0 := by
    calc
      (d * 6) • f b = d • ((6 : ℤ) • f b) := by rw [smul_smul]
      _ = d • (m • ((4 : ℤ) • f a)) := by rw [hB]
      _ = (m * 4) • (d • f a) := by module
      _ = 0 := by rw [ha₀, smul_zero]
  have haF : IsOfFinAddOrder (f a) :=
    isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨d, hd, ha₀⟩
  have hbF : IsOfFinAddOrder (f b) :=
    isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨d * 6, mul_ne_zero hd (by decide), hb₀⟩
  let A := AddSubgroup.zmultiples (f a)
  let B := AddSubgroup.zmultiples (f b)
  let K := A ⊔ B
  have hK : Subgroup.closure {a, b} ≤ K.toSubgroup.comap F := by
    rw [Subgroup.closure_le]
    intro g hg
    rcases Set.mem_insert_iff.mp hg with rfl | hg
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩)
    · rw [Set.mem_singleton_iff.mp hg]
      exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, one_zsmul _⟩)
  letI : Finite A := haF.finite_zmultiples.to_subtype
  letI : Finite B := hbF.finite_zmultiples.to_subtype
  refine (Set.finite_range (fun p : A × B => p.1.val + p.2.val)).subset ?_
  rintro _ ⟨g, rfl⟩
  have hg : f g ∈ K := hK (hgen.symm ▸ Subgroup.mem_top g)
  obtain ⟨x, y, he⟩ := AddSubgroup.mem_sup'.mp hg
  exact ⟨(x, y), he⟩

noncomputable section

private abbrev Coeff := AddCommGrpCat.of ℤ
private abbrev Sing (X : TopCat) := TopCat.toSSet.obj X
private abbrev Chains (X : TopCat) := (Sing X).chainComplex Coeff
private abbrev Op (X : TopCat) := (Chains X).opcycles 1

private def edgeSimplex {X : TopCat} (p : C(I, X)) : Sing X _⦋1⦌ :=
  TopCat.toSSetObj₁Equiv.symm
    (TopCat.ofHom (p.comp ⟨TopCat.I.homeomorph, TopCat.I.homeomorph.continuous⟩))

private def edgeClass {X : TopCat} (p : C(I, X)) : Op X :=
  ((Sing X).ιChainComplex (edgeSimplex p) ≫ (Chains X).pOpcycles 1) (1 : ℤ)

private lemma edgeSimplex_apply {X : TopCat} (p : C(I, X))
    (s : stdSimplex ℝ (Fin 2)) :
    X.toSSetObjEquiv _ (edgeSimplex p) s = p (stdSimplexHomeomorphUnitInterval s) := by
  change ((X.toSSetObjEquiv (op ⦋1⦌))
    ((X.toSSetObjEquiv (op ⦋1⦌)).symm _)) s = _
  rw [Equiv.apply_symm_apply]
  rfl

private lemma faceRelation {X : TopCat} (s : Sing X _⦋2⦌)
    (p q r : C(I, X)) (hp : (Sing X).δ 2 s = edgeSimplex p)
    (hq : (Sing X).δ 0 s = edgeSimplex q) (hr : (Sing X).δ 1 s = edgeSimplex r) :
    edgeClass r = edgeClass p + edgeClass q := by
  have h : ((Sing X).ιChainComplex s ≫ (Chains X).d 2 1) ≫ (Chains X).pOpcycles 1 = 0 := by
    rw [Category.assoc, HomologicalComplex.d_pOpcycles, comp_zero]
  rw [SSet.ιChainComplex_d, Fin.sum_univ_three, hq, hr, hp] at h
  norm_num [Preadditive.add_comp, Preadditive.neg_comp] at h
  have h' := ConcreteCategory.congr_hom h (1 : ℤ)
  change edgeClass q + -edgeClass r + edgeClass p = 0 at h'
  calc
    edgeClass r = edgeClass r + (edgeClass q + -edgeClass r + edgeClass p) := by
      rw [h', add_zero]
    _ = edgeClass p + edgeClass q := by abel

private def triParam (w : Fin 3 → I) : C(stdSimplex ℝ (Fin 3), I) where
  toFun s := ⟨∑ i, (w i : ℝ) * s i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (w i).2.1 (stdSimplex.zero_le s i)),
    calc
      ∑ i, (w i : ℝ) * s i ≤ ∑ i, s i := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_of_le_one_left (stdSimplex.zero_le s i) (w i).2.2
      _ = 1 := stdSimplex.sum_eq_one s⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun s : stdSimplex ℝ (Fin 3) => ∑ i, (w i : ℝ) * s.val i)
    exact continuous_finsetSum _ (fun i _ =>
      continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))

private lemma triParam_face (w : Fin 3 → I) (i : Fin 3) (s : stdSimplex ℝ (Fin 2)) :
    (triParam w (stdSimplex.map i.succAbove s) : ℝ) =
      (w (i.succAbove 0) : ℝ) * (1 - s 1) + (w (i.succAbove 1) : ℝ) * s 1 := by
  have hs : s 0 = 1 - s 1 := by linarith [stdSimplex.add_eq_one s]
  change (∑ j, (w j : ℝ) * stdSimplex.map i.succAbove s j) = _
  simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_filter,
    Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases i <;> norm_num [Fin.succAbove, Fin.lt_def, Fin.ext_iff, hs]

private lemma faceOfTriangle {X : TopCat} (s : C(stdSimplex ℝ (Fin 3), X))
    (i : Fin 3) (p : C(I, X))
    (h : ∀ t, s (stdSimplex.map i.succAbove t) = p (stdSimplexHomeomorphUnitInterval t)) :
    (Sing X).δ i ((X.toSSetObjEquiv (op ⦋2⦌)).symm s) = edgeSimplex p := by
  apply (X.toSSetObjEquiv (op ⦋1⦌)).injective
  ext t
  rw [TopCat.toSSetObjEquiv_δ_apply, edgeSimplex_apply, Equiv.apply_symm_apply]
  exact h t

private lemma edgeClass_const {X : TopCat} (x : X) :
    edgeClass (ContinuousMap.const I x) = 0 := by
  let s := (X.toSSetObjEquiv (op ⦋2⦌)).symm (ContinuousMap.const _ x)
  have h (i : Fin 3) : (Sing X).δ i s = edgeSimplex (ContinuousMap.const I x) :=
    faceOfTriangle _ i _ (fun _ => rfl)
  have h' := faceRelation s _ _ _ (h 2) (h 0) (h 1)
  exact add_left_cancel (h'.symm.trans (add_zero _).symm)

private lemma edgeClass_trans {X : TopCat} {x y z : X} (p : Path x y) (q : Path y z) :
    edgeClass (p.trans q).toContinuousMap =
      edgeClass p.toContinuousMap + edgeClass q.toContinuousMap := by
  let m : I := ⟨1 / 2, by constructor <;> norm_num⟩
  let w : Fin 3 → I := ![0, m, 1]
  let k := (p.trans q).toContinuousMap.comp (triParam w)
  let s := (X.toSSetObjEquiv (op ⦋2⦌)).symm k
  apply faceRelation s
  · apply faceOfTriangle
    intro t
    change (p.trans q) (triParam w (stdSimplex.map (2 : Fin 3).succAbove t)) = p _
    have hParam : (triParam w (stdSimplex.map (2 : Fin 3).succAbove t) : ℝ) = t 1 / 2 := by
      rw [triParam_face]
      change 0 * (1 - t 1) + 1 / 2 * t 1 = _
      ring
    rw [Path.trans_apply, dif_pos (by rw [hParam]; linarith [stdSimplex.le_one t 1])]
    congr 1
    apply Subtype.ext
    change 2 * (triParam w (stdSimplex.map (2 : Fin 3).succAbove t) : ℝ) = t 1
    linarith
  · apply faceOfTriangle
    intro t
    change (p.trans q) (triParam w (stdSimplex.map (0 : Fin 3).succAbove t)) = q _
    have hParam : (triParam w (stdSimplex.map (0 : Fin 3).succAbove t) : ℝ) =
        (1 + t 1) / 2 := by
      rw [triParam_face]
      change 1 / 2 * (1 - t 1) + 1 * t 1 = _
      ring
    rw [Path.trans_apply]
    split
    · rename_i h
      have ht : t 1 = 0 := by linarith [stdSimplex.zero_le t 1]
      have h0 : stdSimplexHomeomorphUnitInterval t = 0 := Subtype.ext ht
      have h1 : (⟨2 * (triParam w (stdSimplex.map (0 : Fin 3).succAbove t) : ℝ), by
        rw [hParam, ht]; constructor <;> norm_num⟩ : I) = 1 := Subtype.ext (by
          change 2 * (triParam w (stdSimplex.map (0 : Fin 3).succAbove t) : ℝ) = 1
          linarith)
      rw [h1, h0, p.target, q.source]
    · congr 1
      apply Subtype.ext
      change 2 * (triParam w (stdSimplex.map (0 : Fin 3).succAbove t) : ℝ) - 1 = t 1
      linarith
  · apply faceOfTriangle
    intro t
    change (p.trans q) (triParam w (stdSimplex.map (1 : Fin 3).succAbove t)) =
      (p.trans q) _
    congr 1
    apply Subtype.ext
    change (triParam w (stdSimplex.map (1 : Fin 3).succAbove t) : ℝ) = t 1
    rw [triParam_face]
    change 0 * (1 - t 1) + 1 * t 1 = _
    ring

private lemma edgeClass_homotopic {X : TopCat} {x y : X} {p q : Path x y}
    (h : p.Homotopic q) : edgeClass p.toContinuousMap = edgeClass q.toContinuousMap := by
  obtain ⟨F⟩ := h
  let u : Fin 3 → I := ![0, 0, 1]
  let v : Fin 3 → I := ![0, 1, 1]
  let diag : C(I, X) := F.toHomotopy.toContinuousMap.comp
    ((ContinuousMap.id I).prodMk (ContinuousMap.id I))
  let f := F.toHomotopy.toContinuousMap.comp ((triParam u).prodMk (triParam v))
  let g := F.toHomotopy.toContinuousMap.comp ((triParam v).prodMk (triParam u))
  have hu0 (t : stdSimplex ℝ (Fin 2)) :
      triParam u (stdSimplex.map (0 : Fin 3).succAbove t) = stdSimplexHomeomorphUnitInterval t := by
    apply Subtype.ext
    rw [triParam_face]
    change 0 * (1 - t 1) + 1 * t 1 = t 1
    ring
  have hu1 (t : stdSimplex ℝ (Fin 2)) :
      triParam u (stdSimplex.map (1 : Fin 3).succAbove t) = stdSimplexHomeomorphUnitInterval t := by
    apply Subtype.ext
    rw [triParam_face]
    change 0 * (1 - t 1) + 1 * t 1 = t 1
    ring
  have hu2 (t : stdSimplex ℝ (Fin 2)) :
      triParam u (stdSimplex.map (2 : Fin 3).succAbove t) = 0 := by
    apply Subtype.ext
    rw [triParam_face]
    change 0 * (1 - t 1) + 0 * t 1 = 0
    ring
  have hv0 (t : stdSimplex ℝ (Fin 2)) :
      triParam v (stdSimplex.map (0 : Fin 3).succAbove t) = 1 := by
    apply Subtype.ext
    rw [triParam_face]
    change 1 * (1 - t 1) + 1 * t 1 = 1
    ring
  have hv1 (t : stdSimplex ℝ (Fin 2)) :
      triParam v (stdSimplex.map (1 : Fin 3).succAbove t) = stdSimplexHomeomorphUnitInterval t := by
    apply Subtype.ext
    rw [triParam_face]
    change 0 * (1 - t 1) + 1 * t 1 = t 1
    ring
  have hv2 (t : stdSimplex ℝ (Fin 2)) :
      triParam v (stdSimplex.map (2 : Fin 3).succAbove t) = stdSimplexHomeomorphUnitInterval t := by
    apply Subtype.ext
    rw [triParam_face]
    change 0 * (1 - t 1) + 1 * t 1 = t 1
    ring
  have hF : edgeClass diag = edgeClass p.toContinuousMap + edgeClass (ContinuousMap.const I y) := by
    apply faceRelation ((X.toSSetObjEquiv (op ⦋2⦌)).symm f)
    · apply faceOfTriangle
      intro t
      change F (triParam u _, triParam v _) = p _
      rw [hu2, hv2]
      exact F.toHomotopy.apply_zero _
    · apply faceOfTriangle
      intro t
      change F (triParam u _, triParam v _) = y
      rw [hu0, hv0, F.target]
    · apply faceOfTriangle
      intro t
      change F (triParam u _, triParam v _) =
        F (stdSimplexHomeomorphUnitInterval t, stdSimplexHomeomorphUnitInterval t)
      rw [hu1, hv1]
  have hG : edgeClass diag = edgeClass (ContinuousMap.const I x) + edgeClass q.toContinuousMap := by
    apply faceRelation ((X.toSSetObjEquiv (op ⦋2⦌)).symm g)
    · apply faceOfTriangle
      intro t
      change F (triParam v _, triParam u _) = x
      rw [hv2, hu2, F.source]
    · apply faceOfTriangle
      intro t
      change F (triParam v _, triParam u _) = q _
      rw [hv0, hu0]
      exact F.toHomotopy.apply_one _
    · apply faceOfTriangle
      intro t
      change F (triParam v _, triParam u _) =
        F (stdSimplexHomeomorphUnitInterval t, stdSimplexHomeomorphUnitInterval t)
      rw [hv1, hu1]
  simp only [edgeClass_const, add_zero, zero_add] at hF hG
  exact hF.symm.trans hG

private def pathClass {X : TopCat} {a b : X} (p : Path.Homotopic.Quotient a b) : Op X :=
  @Quotient.lift _ _ (Path.Homotopic.setoid a b)
    (fun r : Path a b => edgeClass r.toContinuousMap)
    (fun _ _ h => edgeClass_homotopic h) p

private lemma pathClass_trans {X : TopCat} {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    pathClass (p.trans q) = pathClass p + pathClass q := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact edgeClass_trans p q

private theorem firstHomologyFinite {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (x : X)
    (h : ∀ (M : Type) [AddCommGroup M] (f : FundamentalGroup X x → M),
      (∀ a b, f (a * b) = f a + f b) → (Set.range f).Finite) :
    Finite (((singularHomologyFunctor AddCommGrpCat 1).obj
      (AddCommGrpCat.of ℤ)).obj (TopCat.of X)) := by
  let T := TopCat.of X
  change Finite ↥((Chains T).homology 1)
  have hmul (a b : FundamentalGroup X x) :
      pathClass (X := T) (a * b) = pathClass (X := T) a + pathClass (X := T) b := by
    rw [FundamentalGroup.mul_def, pathClass_trans, add_comm]
  let P : FundamentalGroup X x →* Multiplicative (Op T) :=
    { toFun := pathClass (X := T)
      map_one' := by
        have he := hmul 1 1
        rw [one_mul] at he
        change pathClass (X := T) (1 : FundamentalGroup X x) = 0
        exact add_left_cancel (he.symm.trans (add_zero _).symm)
      map_mul' := hmul }
  let S := P.toAdditiveLeft.range
  have hS : (S : Set (Op T)).Finite := h (Op T) (pathClass (X := T)) hmul
  let Q := AddCommGrpCat.of (Op T ⧸ S)
  let q : Op T ⟶ Q := AddCommGrpCat.ofHom (QuotientAddGroup.mk' S)
  let edgeValue (p : C(I, T)) : Q := q (edgeClass p)
  have htrans {a b c : X} (p : Path a b) (r : Path b c) :
      edgeValue (p.trans r).toContinuousMap =
        edgeValue p.toContinuousMap + edgeValue r.toContinuousMap := by
    dsimp only [edgeValue]
    rw [edgeClass_trans]
    exact map_add (ConcreteCategory.hom q) _ _
  have hloop (p : Path x x) : edgeValue p.toContinuousMap = 0 := by
    change QuotientAddGroup.mk' S (edgeClass p.toContinuousMap) = 0
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    exact ⟨Additive.ofMul (Path.Homotopic.Quotient.mk p : FundamentalGroup X x), rfl⟩
  let toPoint (y : X) : Path x y := PathConnectedSpace.somePath x y
  let value (y : X) : Q := edgeValue (toPoint y).toContinuousMap
  have hpath {a b : X} (p : Path a b) : edgeValue p.toContinuousMap = value b - value a := by
    have h₁ := hloop (((toPoint a).trans p).trans (toPoint b).symm)
    have h₂ := hloop ((toPoint b).trans (toPoint b).symm)
    rw [htrans, htrans] at h₁
    rw [htrans] at h₂
    change value a + edgeValue p.toContinuousMap +
      edgeValue (toPoint b).symm.toContinuousMap = 0 at h₁
    change value b + edgeValue (toPoint b).symm.toContinuousMap = 0 at h₂
    calc
      edgeValue p.toContinuousMap =
          (value a + edgeValue p.toContinuousMap +
            edgeValue (toPoint b).symm.toContinuousMap) -
          (value b + edgeValue (toPoint b).symm.toContinuousMap) +
          (value b - value a) := by abel
      _ = value b - value a := by rw [h₁, h₂, sub_self, zero_add]
  let vertexMap (v : Sing T _⦋0⦌) : Coeff ⟶ Q :=
    AddCommGrpCat.ofHom (zmultiplesHom Q (value (TopCat.toSSetObj₀Equiv v)))
  let F : (Chains T).X 0 ⟶ Q := Limits.Sigma.desc vertexMap
  have hF (v : Sing T _⦋0⦌) : (Sing T).ιChainComplex v ≫ F = vertexMap v :=
    Limits.Sigma.ι_desc vertexMap v
  have hFactor : (Chains T).d 1 0 ≫ F = (Chains T).pOpcycles 1 ≫ q := by
    apply SSet.chainComplex_hom_ext
    intro s
    rw [← Category.assoc, ← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_two]
    norm_num [Preadditive.add_comp, Preadditive.neg_comp, hF]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext_int
    let p : Path (TopCat.toSSetObj₀Equiv ((Sing T).δ 1 s))
        (TopCat.toSSetObj₀Equiv ((Sing T).δ 0 s)) :=
      { toContinuousMap := (T.toSSetObj₁Equiv s).hom.comp
          ⟨TopCat.I.homeomorph.symm, TopCat.I.homeomorph.symm.continuous⟩
        source' := TopCat.toSSetObj₁Equiv_apply_zero s
        target' := TopCat.toSSetObj₁Equiv_apply_one s }
    have hs : edgeSimplex p.toContinuousMap = s := by
      apply T.toSSetObj₁Equiv.injective
      let m : TopCat.I ⟶ T :=
        TopCat.ofHom (p.toContinuousMap.comp
          ⟨TopCat.I.homeomorph, TopCat.I.homeomorph.continuous⟩)
      change T.toSSetObj₁Equiv (T.toSSetObj₁Equiv.symm m) = T.toSSetObj₁Equiv s
      rw [T.toSSetObj₁Equiv.apply_symm_apply]
      ext t
      change (T.toSSetObj₁Equiv s) (TopCat.I.homeomorph.symm (TopCat.I.homeomorph t)) = _
      rw [Homeomorph.symm_apply_apply]
    have hps := (hpath p).symm
    dsimp only [edgeValue, edgeClass] at hps
    rw [hs, AddCommGrpCat.comp_apply] at hps
    rw [AddCommGrpCat.comp_apply]
    change (1 : ℤ) • value (TopCat.toSSetObj₀Equiv ((Sing T).δ 0 s)) +
        - ((1 : ℤ) • value (TopCat.toSSetObj₀Equiv ((Sing T).δ 1 s))) = _
    simpa only [one_zsmul, sub_eq_add_neg, AddCommGrpCat.comp_apply] using hps
  -- Modulo the loop image, the edge classes factor through the boundary.
  have hZero : (Chains T).homologyι 1 ≫ q = 0 := by
    rw [← cancel_epi ((Chains T).homologyπ 1), comp_zero, ← Category.assoc,
      HomologicalComplex.homology_π_ι, Category.assoc, ← hFactor, ← Category.assoc,
      HomologicalComplex.iCycles_d, zero_comp]
  let embedding (y : (Chains T).homology 1) : S :=
    ⟨(Chains T).homologyι 1 y, by
      rw [← QuotientAddGroup.ker_mk' S, AddMonoidHom.mem_ker]
      exact ConcreteCategory.congr_hom hZero y⟩
  letI : Finite S := hS.to_subtype
  exact Finite.of_injective embedding
    (fun a b he => (AddCommGrpCat.mono_iff_injective _).mp inferInstance (congrArg Subtype.val he))

end

end MO440243

theorem OMA.solution : type_of% @OMA.S_mo_440243.main := by
  obtain ⟨Γ, hΓ, hcpt, hp, a, b, m, n, hb, hab, hgen⟩ := MO440243.triangleLattice
  letI := hp
  refine ⟨Γ, hΓ, hcpt, ?_⟩
  apply MO440243.firstHomologyFinite (QuotientGroup.mk (1 : OMA.S_mo_440243.SL2R))
  intro M _ f hf
  exact MO440243.triangleImageFinite a b m n hb hab hgen f hf
