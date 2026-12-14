import OMAStatements.S_mo_286796

/-!
In characteristic three the translated equation is (y - 1)² = x³.
The parameter x / (y - 1) gives the affine coordinates (t⁻², 1 + t⁻³)
and sends the point at infinity to zero. The chord and tangent formulas
verify addition in this parameter.
-/

open WeierstrassCurve.Affine

namespace OMA.S_mo_286796

variable {F : Type} [Field F] [CharP F 3]

abbrev ReducedPoint (F : Type) [Field F] := (model F).toAffine.Point

theorem field_three_zero : (3 : F) = 0 := CharP.cast_eq_zero F 3

theorem field_two_ne_zero : (2 : F) ≠ 0 := by
  rw [show (2 : F) = -1 by linear_combination (field_three_zero (F := F)), neg_ne_zero]
  exact one_ne_zero

theorem nonsingular_form (x y : F) :
    (model F).toAffine.Nonsingular x y ↔ (y - 1) ^ 2 = x ^ 3 ∧ y - 1 ≠ 0 := by
  have h3 : (3 : F) = 0 := field_three_zero
  have hs : 2 * y + 1 = 2 * (y - 1) := by linear_combination h3
  rw [nonsingular_iff', equation_iff]
  simp [model, WeierstrassCurve.toAffine, h3, hs, field_two_ne_zero]
  intro _
  constructor
  · intro h
    linear_combination h - (y + 2) * h3
  · intro h
    linear_combination h + (y + 2) * h3

theorem param_nonsingular {a : F} (ha : a ≠ 0) :
    (model F).toAffine.Nonsingular (a⁻¹ ^ 2) (1 + a⁻¹ ^ 3) := by
  rw [nonsingular_form, add_sub_cancel_left]
  exact ⟨by ring, pow_ne_zero _ (inv_ne_zero ha)⟩

variable [DecidableEq F]

noncomputable def paramPoint (a : F) : ReducedPoint F :=
  if ha : a = 0 then 0 else Point.some _ _ (param_nonsingular ha)

noncomputable def pointParam : ReducedPoint F → F
  | .zero => 0
  | .some x y _ => x / (y - 1)

@[simp] theorem paramPoint_zero : paramPoint (0 : F) = 0 := by simp [paramPoint]

theorem paramPoint_nonzero {a : F} (ha : a ≠ 0) :
    paramPoint a = Point.some _ _ (param_nonsingular ha) := dif_neg ha

theorem pointParam_paramPoint (a : F) : pointParam (paramPoint a) = a := by
  by_cases ha : a = 0
  · subst a
    rw [paramPoint_zero]
    rfl
  · rw [paramPoint_nonzero ha]
    simp only [pointParam, add_sub_cancel_left]
    field_simp

theorem paramPoint_pointParam (P : ReducedPoint F) : paramPoint (pointParam P) = P := by
  cases P with
  | zero => exact paramPoint_zero
  | some x y hn =>
    obtain ⟨he, hy⟩ := (nonsingular_form x y).mp hn
    have hx : x ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 3 ≠ 0)] at he
      exact pow_ne_zero _ hy he
    simp only [pointParam]
    rw [paramPoint_nonzero (div_ne_zero hx hy)]
    have hx' : (x / (y - 1))⁻¹ ^ 2 = x := by
      rw [inv_div, div_pow, he, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
    have hy' : 1 + (x / (y - 1))⁻¹ ^ 3 = y := by
      rw [inv_div, div_pow, pow_succ (y - 1) 2, he, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
      ring
    congr 1

end OMA.S_mo_286796

open WeierstrassCurve.Affine

namespace OMA.S_mo_286796

variable {F : Type} [Field F]

private theorem model_negY (x y : F) :
    (model F).toAffine.negY x y = -y - 1 := by
  simp [negY, model, WeierstrassCurve.toAffine]

private theorem model_addX (x y l : F) :
    (model F).toAffine.addX x y l = l ^ 2 - x - y := by
  simp [addX, model, WeierstrassCurve.toAffine]

private theorem model_addY (x y v l : F) :
    (model F).toAffine.addY x y v l =
      -(l * ((model F).toAffine.addX x y l - x) + v) - 1 := by
  rw [addY, model_negY, negAddY]

variable [CharP F 3]

private theorem param_neg_coords (a : F) :
    (-a)⁻¹ ^ 2 = a⁻¹ ^ 2 ∧
      1 + (-a)⁻¹ ^ 3 = -(1 + a⁻¹ ^ 3) - 1 := by
  rw [inv_neg, neg_sq]
  refine ⟨rfl, ?_⟩
  linear_combination (field_three_zero (F := F))

variable [DecidableEq F]

private theorem param_add_cancel {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hs : a + b = 0) :
    paramPoint (a + b) = paramPoint a + paramPoint b := by
  rw [hs, paramPoint_zero, paramPoint_nonzero ha, paramPoint_nonzero hb]
  symm
  apply Point.add_of_Y_eq
  · rw [show a = -b from eq_neg_of_add_eq_zero_left hs, (param_neg_coords b).1]
  · rw [model_negY]
    conv_lhs => rw [show a = -b from eq_neg_of_add_eq_zero_left hs]
    exact (param_neg_coords b).2

private theorem param_add_self {a : F} (ha : a ≠ 0) :
    paramPoint (a + a) = paramPoint a + paramPoint a := by
  have hsum : a + a = -a := by linear_combination a * (field_three_zero (F := F))
  rw [hsum, paramPoint_nonzero (neg_ne_zero.mpr ha), paramPoint_nonzero ha]
  let x := a⁻¹ ^ 2
  let y := 1 + a⁻¹ ^ 3
  have hy : y ≠ (model F).toAffine.negY x y := by
    rw [model_negY]
    intro he
    have h : (2 : F) * a⁻¹ ^ 3 = 0 := by
      dsimp only [y] at he
      linear_combination he - (field_three_zero (F := F))
    exact (mul_ne_zero field_two_ne_zero (pow_ne_zero _ (inv_ne_zero ha))) h
  have hl : (model F).toAffine.slope x x y y = 0 := by
    rw [slope_of_Y_ne rfl hy]
    simp [model, WeierstrassCurve.toAffine, field_three_zero]
  rw [Point.add_of_Y_ne hy]
  have hx' : (model F).toAffine.addX x x ((model F).toAffine.slope x x y y) = x := by
    rw [hl, model_addX]
    linear_combination -x * (field_three_zero (F := F))
  have hy' : (model F).toAffine.addY x x y ((model F).toAffine.slope x x y y) = -y - 1 := by
    rw [hl, model_addY, zero_mul, zero_add]
  have hxinv : (-a)⁻¹ ^ 2 = (model F).toAffine.addX x x ((model F).toAffine.slope x x y y) :=
    (param_neg_coords a).1.trans hx'.symm
  have hyinv : 1 + (-a)⁻¹ ^ 3 = (model F).toAffine.addY x x y ((model F).toAffine.slope x x y y) :=
    (param_neg_coords a).2.trans hy'.symm
  congr 1

private theorem param_add_secant {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hs : a + b ≠ 0) :
    paramPoint (a + b) = paramPoint a + paramPoint b := by
  rw [paramPoint_nonzero hs, paramPoint_nonzero ha, paramPoint_nonzero hb]
  let x₁ := a⁻¹ ^ 2
  let x₂ := b⁻¹ ^ 2
  let y₁ := 1 + a⁻¹ ^ 3
  let y₂ := 1 + b⁻¹ ^ 3
  let l := (model F).toAffine.slope x₁ x₂ y₁ y₂
  have hx : x₁ ≠ x₂ := by
    intro he
    dsimp only [x₁, x₂] at he
    simp only [inv_pow, inv_inj] at he
    have h : (a - b) * (a + b) = 0 := by linear_combination he
    exact (mul_ne_zero (sub_ne_zero.mpr hab) hs) h
  have hl : l = (a ^ 2 + a * b + b ^ 2) / (a * b * (a + b)) := by
    dsimp only [l]
    rw [slope_of_X_ne hx, div_eq_div_iff (sub_ne_zero.mpr hx)
      (mul_ne_zero (mul_ne_zero ha hb) hs)]
    dsimp only [x₁, x₂, y₁, y₂]
    field_simp [ha, hb, hs]
    ring
  have hx' : (model F).toAffine.addX x₁ x₂ l = (a + b)⁻¹ ^ 2 := by
    rw [model_addX, hl]
    dsimp only [x₁, x₂]
    field_simp [ha, hb, hs]
    ring
  have hy' : (model F).toAffine.addY x₁ x₂ y₁ l = 1 + (a + b)⁻¹ ^ 3 := by
    rw [model_addY, hx', hl]
    dsimp only [x₁, y₁]
    let z := (a ^ 2 + a * b + b ^ 2) / (a * b * (a + b)) * ((a + b)⁻¹ ^ 2 - a⁻¹ ^ 2)
    change -(z + (1 + a⁻¹ ^ 3)) - 1 = 1 + (a + b)⁻¹ ^ 3
    have h : z + a⁻¹ ^ 3 + (a + b)⁻¹ ^ 3 = 0 := by
      dsimp only [z]
      field_simp [ha, hb, hs]
      ring
    linear_combination -h - (field_three_zero (F := F))
  rw [Point.add_of_X_ne hx]
  exact (Point.some.injEq ..).mpr ⟨hx'.symm, hy'.symm⟩

theorem paramPoint_add (a b : F) :
    paramPoint (a + b) = paramPoint a + paramPoint b := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hs : a + b = 0
  · exact param_add_cancel ha hb hs
  by_cases hab : a = b
  · subst b
    exact param_add_self ha
  exact param_add_secant ha hb hab hs

end OMA.S_mo_286796

open OMA.S_mo_286796

theorem OMA.solution : type_of% @OMA.S_mo_286796.main := by
  refine ⟨?_, ?_⟩
  · change Squarefree (3 : ℕ)
    exact (Nat.prime_iff.mp Nat.prime_three).squarefree
  · intro F _ _ _
    let e : F ≃+ ReducedPoint F :=
      { toFun := paramPoint
        invFun := pointParam
        left_inv := pointParam_paramPoint
        right_inv := paramPoint_pointParam
        map_add' := paramPoint_add }
    refine ⟨⟨e.symm⟩, fun P => e.symm.injective ?_⟩
    rw [map_nsmul, map_zero, nsmul_eq_mul, CharP.cast_eq_zero F 3, zero_mul]
