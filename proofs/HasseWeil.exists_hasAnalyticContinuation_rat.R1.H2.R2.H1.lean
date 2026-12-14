import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2
import Mathlib

/-!
# Invariance of the Weierstrass L-function

A change between minimal models has unit scale and integral translation parameters. Its
reduction preserves point counts and the splitting of the polynomial for the tangent slopes.

The local argument is adapted from `proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean`
(@mnewlin, local model argument by @kaleidoKurt and tangent slope identity by @paulogeyer).
-/

namespace HasseWeilVariableChange

open WeierstrassCurve Polynomial

section Points

variable {F : Type*} [Field F]

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

/-- This change preserves nonsingularity even on a singular special fiber. -/
private lemma nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (C.u ^ 2 * p.1 + C.r)
        (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (C.u ^ 2 * p.1 + C.r) 0
          (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
    ext <;> simp [VariableChange.mul_def] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

private lemma point_card_change (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let coord (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
  let e : (F × F) ≃ (F × F) := {
    toFun := coord
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := by ext <;> (simp [coord] <;> field_simp <;> ring)
    right_inv p := by ext <;> simp [coord] <;> field_simp <;> ring }
  apply Nat.card_congr
  exact (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv (nonsingular_coord W C)).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

end Points

section Polynomial

variable {R : Type*} [CommRing R]

/-- The polynomial used in the test for split multiplicative reduction. -/
private noncomputable def tangentPolynomial (W : WeierstrassCurve R) : R[X] :=
  C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)

private lemma tangentPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) :
    (tangentPolynomial W).map φ = tangentPolynomial (W.map φ) := by
  simp [tangentPolynomial, map_ofNat]

private lemma quad_comp (a b c u s v : R) :
    C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
    C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
      C (v * (c - a * s ^ 2 - b * s)) := by
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
    map_sub, map_pow, map_ofNat]
  ring

variable {F : Type*} [Field F]

/-- The change of variables induces the affine substitution on tangent slopes. -/
private lemma tangentPolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    tangentPolynomial (V • W) =
      C ((V.u⁻¹ : Fˣ) : F) ^ 6 * (tangentPolynomial W).comp (C (V.u : F) * X + C V.s) := by
  rw [← map_pow, tangentPolynomial, tangentPolynomial, quad_comp]
  simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  congr 3
  all_goals congr 1
  all_goals field_simp <;> unfold WeierstrassCurve.c₄ <;> ring

private lemma tangentPolynomial_splits_iff (W : WeierstrassCurve F) (V : VariableChange F) :
    (tangentPolynomial (V • W)).Splits ↔ (tangentPolynomial W).Splits := by
  have forward (U : WeierstrassCurve F) (C' : VariableChange F) (h : (tangentPolynomial U).Splits) :
      (tangentPolynomial (C' • U)).Splits := by
    rw [tangentPolynomial_change]
    refine ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one ?_)
    compute_degree
  exact ⟨fun h ↦ by simpa using forward (V • W) V⁻¹ h, forward W V⟩

end Polynomial

section Fiber

variable {F : Type*} [Field F]

open scoped Classical in
/-- The Euler polynomial read directly from a special fiber. -/
private noncomputable def fiberPolynomial (W : WeierstrassCurve F) : ℤ[X] :=
  let q : ℤ := Nat.card F
  let a : ℤ := q + 1 - Nat.card W.toAffine.Point
  if W.Δ ≠ 0 then 1 - C a * X + C q * X ^ 2
  else if W.c₄ ≠ 0 ∧ (tangentPolynomial W).Splits then 1 - X
  else if W.c₄ ≠ 0 then 1 + X else 1

private lemma fiberPolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    fiberPolynomial (V • W) = fiberPolynomial W := by
  classical
  simp [fiberPolynomial, variableChange_Δ, variableChange_c₄, tangentPolynomial_splits_iff,
    point_card_change W V]

end Fiber

section IntegralChange

variable {F : Type*} [Field F]

/-- Subtracting the b₈ transformation from r times the b₆ transformation
gives a monic quartic for r in every characteristic. -/
private lemma r_quartic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.r ^ 4 = W.b₄ * V.r ^ 2 + (2 * W.b₆ + (V.u : F) ^ 6 * (V • W).b₆) * V.r +
      (W.b₈ - (V.u : F) ^ 8 * (V • W).b₈) := by
  rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma s_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.s ^ 2 = -W.a₁ * V.s + (W.a₂ + 3 * V.r - (V.u : F) ^ 2 * (V • W).a₂) := by
  rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma t_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.t ^ 2 = (-W.a₃ - V.r * W.a₁) * V.t +
      (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - (V.u : F) ^ 6 * (V • W).a₆) := by
  rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma lift_quartic (x : K) (a b c : R) (h : x ^ 4 = algebraMap R K a * x ^ 2 +
    algebraMap R K b * x + algebraMap R K c) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private lemma lift_quadratic (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x +
    algebraMap R K b) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - (C a * X + C b),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

/-- A change between integral models whose scale lifts to a unit is integral. -/
private lemma change_lifts (U W : WeierstrassCurve R) (V : VariableChange K) (u : Rˣ)
    (hu : algebraMap R K (u : R) = (V.u : K)) (hw : V • U⁄K = W⁄K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = V := by
  obtain ⟨r, hr⟩ := lift_quartic V.r U.b₄ (2 * U.b₆ + (u : R) ^ 6 * W.b₆)
    (U.b₈ - (u : R) ^ 8 * W.b₈) (by
      have h := r_quartic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, map_ofNat] using h)
  obtain ⟨s, hs⟩ := lift_quadratic V.s (-U.a₁) (U.a₂ + 3 * r - (u : R) ^ 2 * W.a₂) (by
    have h := s_quadratic (U⁄K) V
    rw [hw] at h
    simpa [baseChange, hu, hr, map_ofNat] using h)
  obtain ⟨t, ht⟩ := lift_quadratic V.t (-U.a₃ - r * U.a₁)
    (U.a₆ + r * U.a₄ + r ^ 2 * U.a₂ + r ^ 3 - (u : R) ^ 6 * W.a₆) (by
      have h := t_quadratic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, hr] using h)
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

end IntegralChange

section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

/-- The local polynomial is determined by the reduction of the chosen minimal model. -/
private lemma localPolynomial_eq_fiber (W : WeierstrassCurve K) :
    W.localPolynomial R = fiberPolynomial ((W.minimal R).reduction R) := by
  classical
  let U := W.minimal R
  let D := U.reduction R
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 :=
    (hasGoodReduction_iff_isElliptic_reduction R).trans
      (D.isElliptic_iff.trans isUnit_iff_ne_zero)
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ (tangentPolynomial D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    change (∃ _ : U.HasMultiplicativeReduction R,
      ((tangentPolynomial (U.integralModel R)).map (residue R)).Splits) ↔ _
    rw [tangentPolynomial_map, exists_prop, mult]
    rfl
  unfold fiberPolynomial localPolynomial
  change (if U.HasGoodReduction R then _ else if U.HasSplitMultiplicativeReduction R then _
    else if U.HasMultiplicativeReduction R then _ else _) = _
  rw [good, split, mult]
  by_cases h : D.Δ = 0 <;> simp [h, D, U]

/-- An integral variable change descends to the special fibers of minimal models. -/
private lemma reduction_change {U V : WeierstrassCurve K} [IsMinimal R U] [IsMinimal R V]
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • U = V) :
    V.reduction R = C'.map (residue R) • U.reduction R := by
  have hi : C' • U.integralModel R = V.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (C' • U.integralModel R).map (algebraMap R K) = (V.integralModel R).map (algebraMap R K)
    rw [← map_variableChange]
    change C'.map (algebraMap R K) • ((U.integralModel R)⁄K) = (V.integralModel R)⁄K
    rwa [baseChange_integralModel_eq, baseChange_integralModel_eq]
  rw [reduction, reduction, map_variableChange, hi]

/-- An integral change between the chosen minimal models preserves their local polynomials. -/
private lemma localPolynomial_eq_of_integral_change (W V : WeierstrassCurve K)
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • W.minimal R = V.minimal R) :
    W.localPolynomial R = V.localPolynomial R := by
  rw [localPolynomial_eq_fiber, localPolynomial_eq_fiber, reduction_change R C' h,
    fiberPolynomial_change]

private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma unit_lifts (u : Kˣ)
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u : K) = 1) :
    ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = u := by
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one h.le
  rw [← ha] at h
  have hau : IsUnit a := notMem_maximalIdeal.mp
    ((valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mp h)
  exact ⟨hau.unit, Units.ext (by simpa using ha)⟩

/-- A change between two minimal models of an elliptic curve is integral,
including when the residue characteristic is two or three. -/
private lemma minimal_change_lifts {U W : WeierstrassCurve K} [U.IsElliptic] [IsMinimal R U]
    [IsMinimal R W] (J : VariableChange K) (hJ : J • U = W) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = J := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hJi : J⁻¹ • W = U := by rw [← hJ, inv_smul_smul]
  let : IsIntegral R (J • U) := hJ ▸ inferInstance
  let : IsIntegral R (J⁻¹ • W) := hJi ▸ inferInstance
  have hD : v (J • U).Δ = v U.Δ := le_antisymm (val_le_minimal R U J)
    (by simpa only [hJi, hJ] using val_le_minimal R W J⁻¹)
  rw [variableChange_Δ, map_mul, map_pow] at hD
  have hne : v U.Δ ≠ 0 := (map_ne_zero v).mpr U.isUnit_Δ.ne_zero
  have hp : v ((J.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hne (by simpa using hD)
  have hu := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu'⟩ := unit_lifts R J.u (by simpa [Units.val_inv_eq_inv_val] using hu)
  apply change_lifts (U.integralModel R) (W.integralModel R) J u (congrArg Units.val hu')
  simpa only [baseChange_integralModel_eq] using hJ

/-- The local polynomial at a DVR is invariant under changes of variables over its fraction field. -/
private lemma localPolynomial_change (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • W.minimal R = (J • W).minimal R := by simp [D, minimal, mul_smul]
  let : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨C', hC'⟩ := minimal_change_lifts R D hD
  exact (localPolynomial_eq_of_integral_change R W (J • W) C' (by rw [hC', hD])).symm

end Local

private lemma localEulerFactor_change (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).localEulerFactor R = W.localEulerFactor R := by
  simp only [localEulerFactor, localPowerSeries, localPolynomial_change R W C]

end HasseWeilVariableChange

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2.H1 := by
  intro E _ C
  unfold WeierstrassCurve.LFunction
  apply congrArg ArithmeticFunction.eulerProduct
  funext p
  let : (E.baseChange (p.adicCompletion ℚ)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  change ((C • E).map (algebraMap ℚ (p.adicCompletion ℚ))).localEulerFactor
    (p.adicCompletionIntegers ℚ) = _
  rw [← WeierstrassCurve.map_variableChange]
  exact HasseWeilVariableChange.localEulerFactor_change (p.adicCompletionIntegers ℚ)
    (E.baseChange (p.adicCompletion ℚ)) (C.map (algebraMap ℚ (p.adicCompletion ℚ)))
