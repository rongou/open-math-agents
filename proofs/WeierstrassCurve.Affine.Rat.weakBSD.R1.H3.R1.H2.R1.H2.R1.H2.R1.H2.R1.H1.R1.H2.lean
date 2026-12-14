import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 states the same proposition as OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H1_R3_H1_R1_H1_R1_H1_R1.H2,
-- solved in proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.lean (LTS 061b5b8). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/061b5b8d8dbbd3f7caf95d2529a95dc41fc285c4/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

/-!
# Hasse's bound over every finite field

Proves step `WeierstrassCurve.Affine.Rat.weakBSD.R3.H1.R3.H1.R1.H1.R1.H1.R1.H2`: an elliptic curve over a finite field with `q` elements has
`q + 1 - t` points with `|t| ≤ 2 √q`, in every characteristic.

Sources, all Apache-2.0:
* The add-sub identity `sym2x_add_sub_eq_addSubMap_sym2x` and its helpers are backported from
  current Mathlib (`Mathlib/AlgebraicGeometry/EllipticCurve/Affine/AddSubMap.lean`, Michael Stoll),
  which the pinned Mathlib does not have yet; `grobner` calls are replaced by `grind`.
* Odd characteristic: Manin's elementary proof from cslib-frontier
  (`CslibFrontier/Foundations/AlgebraicGeometry/EllipticCurve/`: `VariableChange`, `PointCount`,
  `ManinHeight`, `ManinTwist`, `Hasse`; cslib-frontier PR 4071), with the module syntax removed and
  `hasse_bound_zmod` left out.
* Characteristic 2 (new): the same method with the twists of Chahal, Soomro and Top
  (Rocky Mountain J. Math. 44 (2014)): an Artin-Schreier twist for j = 0 and a scaled twist
  for j ≠ 0.
-/

-- ===== Backport from Mathlib master =====

/-! Backport test: Stoll's add-sub identity and its helpers from Mathlib master (Apache-2.0),
absent from the pinned Mathlib. `grobner` is replaced by `grind`. -/

/-- Lean core's newer name for `dif_pos`. -/
theorem dite_eq_left {c : Prop} {h : Decidable c} (hc : c) {α : Sort*} {t : c → α} {e : ¬ c → α} :
    dite c t e = t hc :=
  dif_pos hc

namespace Polynomial

/-- Newer Mathlib's name for `FiniteField.X_pow_card_sub_X_natDegree_eq`. -/
theorem natDegree_X_pow_sub_X {K : Type*} [Field K] {n : ℕ} (hn : 1 < n) :
    (X ^ n - X : K[X]).natDegree = n :=
  FiniteField.X_pow_card_sub_X_natDegree_eq K hn

/-- Newer Mathlib's name for `FiniteField.X_pow_card_sub_X_ne_zero`. -/
theorem X_pow_sub_X_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 1 < n) : (X ^ n - X : K[X]) ≠ 0 :=
  FiniteField.X_pow_card_sub_X_ne_zero K hn

end Polynomial

namespace FiniteField.Polynomial

open _root_.Polynomial

/-- Newer Mathlib's name for `FiniteField.expand_card`. -/
theorem expand_card {K : Type*} [Field K] [Fintype K] (f : K[X]) :
    expand K (Fintype.card K) f = f ^ Fintype.card K :=
  FiniteField.expand_card f

end FiniteField.Polynomial

namespace WeierstrassCurve.Affine

section Backport

variable {R : Type*} [CommRing R] {W' : Affine R} {F : Type*} [Field F] {W : Affine F}

lemma addX_of_X_ne [DecidableEq F] {x₁ y₁ x₂ y₂ : F} (hn : x₁ ≠ x₂) :
    W.addX x₁ x₂ (W.slope x₁ x₂ y₁ y₂) =
      ((y₁ - y₂) ^ 2 + W.a₁ * (y₁ - y₂) * (x₁ - x₂) - (W.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) /
        (x₁ - x₂) ^ 2 := by
  have h := sub_ne_zero_of_ne hn
  rw [slope_of_X_ne hn, addX]
  field_simp
  ring

lemma den_duplication_eq {x y : R} (h : W'.Equation x y) :
    4 * x ^ 3 + W'.b₂ * x ^ 2 + 2 * W'.b₄ * x + W'.b₆ = (2 * y + W'.a₁ * x + W'.a₃) ^ 2 := by
  have Heq := (W'.equation_iff x y).mp h
  simp only [b₂, b₄, b₆]
  linear_combination -4 * Heq

lemma den_duplication_eq_zero_iff {x y : F} (h : W.Equation x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ = 0 ↔ y = W.negY x y := by
  rw [den_duplication_eq h, sq_eq_zero_iff, negY]
  constructor <;> intro h' <;> linear_combination h'

lemma den_duplication_ne_zero_or_num_duplication_ne_zero {x y : F} (h : W.Nonsingular x y) :
    4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 ∨
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ ≠ 0 := by
  have ⟨h₁, h₂⟩ := (W.nonsingular_iff x y).mp h
  rw [equation_iff x y] at h₁
  by_cases H : 2 * y + W.a₁ * x + W.a₃ = 0
  · right
    replace h₂ : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by grind
    contrapose! h₂
    rw [b₄, b₆, b₈] at h₂
    grind
  · left
    clear h₂
    contrapose! H
    rw [b₂, b₄, b₆] at H
    grind

lemma addX_self_of_Y_ne [DecidableEq F] {x y : F} (h : W.Equation x y) (hn : y ≠ W.negY x y) :
    W.addX x x (W.slope x x y y) =
      (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
  have aux {a b c : F} (h : a ≠ 0) : a ^ 2 * (b * (c / a)) = a * b * c := by
    field_simp
  have hn' := (den_duplication_eq_zero_iff h).not.mpr hn
  refine mul_left_cancel₀ hn' ?_
  have hn'' : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    rw [den_duplication_eq h] at hn'
    exact fun h0 ↦ hn' (by rw [h0]; ring)
  rw [mul_div_cancel₀ _ hn', addX, sub_sub, sub_sub, mul_sub, mul_add]
  simp only [slope, ↓reduceIte, hn]
  rw [negY, show y - (-y - W.a₁ * x - W.a₃) = 2 * y + W.a₁ * x + W.a₃ by ring, div_pow]
  nth_rewrite 1 2 [den_duplication_eq h]
  rw [mul_div_cancel₀ _ <| pow_ne_zero 2 hn'', aux hn'', b₂, b₄, b₆, b₈]
  linear_combination -W.a₁ ^ 2 * (W.equation_iff x y).mp h

end Backport

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine.Point

section Backport

variable {R : Type*} [CommRing R] {W' : Affine R} {F : Type*} [Field F] {W : Affine F}

lemma sym2x_eq {P Q : W'.Point} :
    sym2x P Q =
      ![P.xRep 0 * Q.xRep 0, P.xRep 0 * Q.xRep 1 + P.xRep 1 * Q.xRep 0, P.xRep 1 * Q.xRep 1] :=
  rfl

open Nat in
lemma sym2x_self_eq_addSubMap (P : W'.Point) :
    sym2x P P = (fun i ↦ (addSubMap W' i).eval (sym2x P 0)) := by
  match P with
  | 0 => ext i : 1; fin_cases i <;> simp [addSubMap, sym2x, xRep]
  | some .. => ext i : 1; fin_cases i <;> simp [pow_two, two_mul, addSubMap, sym2x, xRep]

lemma addSubMap_sym2x_some_some {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) :
    (fun i ↦ (addSubMap W i).eval (sym2x (some xP yP hP) (some xQ yQ hQ))) =
      ![(xP * xQ) ^ 2 - W.b₄ * (xP * xQ) - W.b₆ * (xP + xQ) - W.b₈,
        2 * (xP + xQ) * (xP * xQ) + W.b₂ * (xP * xQ) + W.b₄ * (xP + xQ) + W.b₆, (xP - xQ) ^ 2] := by
  ext i : 1
  fin_cases i <;> simp [addSubMap, sym2x, xRep] <;> ring

lemma addSubMap_sym2x_some_self {x y : F} (h : W.Nonsingular x y) :
    (fun i ↦ (addSubMap W i).eval (sym2x (some x y h) (some x y h))) =
      ![x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈,
        4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆, 0] := by
  rw [addSubMap_sym2x_some_some]
  ext i : 1
  fin_cases i <;> dsimp <;> ring

variable [DecidableEq F]

lemma xRep_add_self_of_Y_ne {x y : F} (h : W.Nonsingular x y) (hn : y ≠ W.negY x y) :
    (some x y h + some x y h).xRep =
      ![(x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) /
        (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆), 1] := by
  simp only [add_self_of_Y_ne hn, ← addX_self_of_Y_ne h.1 hn, xRep_some]

lemma xRep_add_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP + some xQ yQ hQ).xRep =
      ![((yP - yQ) ^ 2 + W.a₁ * (yP - yQ) * (xP - xQ) - (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) /
         (xP - xQ) ^ 2, 1] := by
  simp only [add_of_X_ne (h₁ := hP) (h₂ := hQ) hn, xRep_some, addX_of_X_ne hn]

lemma xRep_sub_of_X_ne {xP yP xQ yQ : F} (hP : W.Nonsingular xP yP)
    (hQ : W.Nonsingular xQ yQ) (hn : xP ≠ xQ) :
    (some xP yP hP - some xQ yQ hQ).xRep =
      ![((yP + yQ + W.a₁ * xQ + W.a₃) ^ 2 + W.a₁ * (yP + yQ + W.a₁ * xQ + W.a₃) * (xP - xQ)
           - (W.a₂ + xP + xQ) * (xP - xQ) ^ 2) / (xP - xQ) ^ 2, 1] := by
  simp only [sub_eq_add_neg (some ..), neg_some hQ,
    add_of_X_ne (h₁ := hP) (h₂ := (nonsingular_neg ..).mpr hQ) hn, xRep_some,
    addX_of_X_ne hn]
  grind only [negY]

private lemma sym2x_add_self_zero (P : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + P) 0 = (fun i ↦ (addSubMap W i).eval (sym2x P P)) := by
  match P with
  | 0 => exact ⟨1, one_ne_zero, by ext i : 1; fin_cases i <;> simp [addSubMap, sym2x, xRep]⟩
  | some x y h =>
    rw [addSubMap_sym2x_some_self]
    by_cases H : y = W.negY x y
    · have H' := (den_duplication_eq_zero_iff h.1).mpr H
      rw [H', add_self_of_Y_eq H, sym2x_zero_zero]
      refine ⟨_, (den_duplication_ne_zero_or_num_duplication_ne_zero h).neg_resolve_left H', ?_⟩
      simp
    · have H' := (den_duplication_eq_zero_iff h.1).not.mpr H
      refine ⟨_, H', ?_⟩
      rw [sym2x, xRep_add_self_of_Y_ne h H, xRep_zero]
      ext i : 1
      fin_cases i <;> simp [mul_div_cancel₀ _ H']

/-- `sym2x (P + Q) (P - Q)` is, up to a nonzero scalar, `addSubMap W` applied to `sym2x P Q`. -/
lemma sym2x_add_sub_eq_addSubMap_sym2x (P Q : W.Point) :
    ∃ t : F, t ≠ 0 ∧ t • sym2x (P + Q) (P - Q) = (fun i ↦ (addSubMap W i).eval (sym2x P Q)) := by
  rcases eq_or_ne P Q with rfl | hPQ
  · simpa using P.sym2x_add_self_zero
  rcases eq_or_ne Q (-P) with rfl | hPQ'
  · simpa [sym2x_comm, sym2x_neg_right] using P.sym2x_add_self_zero
  match P, Q with
  | P, 0 => exact ⟨1, one_ne_zero, by simpa using P.sym2x_self_eq_addSubMap⟩
  | 0, Q =>
    refine ⟨1, one_ne_zero, ?_⟩
    simpa [sym2x_comm, sym2x_neg_right] using Q.sym2x_self_eq_addSubMap
  | some xP yP hP, some xQ yQ hQ =>
    have hxPQ : xP ≠ xQ := fun Heq ↦ by
      rcases X_eq_iff.mp Heq with h | h
      · exact hPQ h
      · exact hPQ' (by rw [h, neg_neg])
    refine ⟨(xP - xQ) ^ 2, pow_ne_zero 2 (sub_ne_zero_of_ne hxPQ), ?_⟩
    rw [addSubMap_sym2x_some_some, sym2x, xRep_add_of_X_ne hP hQ hxPQ,
      xRep_sub_of_X_ne hP hQ hxPQ, b₂, b₄, b₆, b₈]
    ext i : 1
    have HeqP := (W.equation_iff xP yP).mp hP.1
    have HeqQ := (W.equation_iff xQ yQ).mp hQ.1
    have hd := sub_ne_zero_of_ne hxPQ
    fin_cases i <;> simp <;> field_simp <;> grind

end Backport

end WeierstrassCurve.Affine.Point

-- ===== VariableChange.lean =====

/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

/-!
# Change of variables on affine Weierstrass points

Relates affine equations, nonsingularity, and the affine group law under an admissible linear
change of variables `C : WeierstrassCurve.VariableChange F` over a field `F`, yielding the additive
group equivalence `(C • W).toAffine.Point ≃+ W.toAffine.Point`.

## Main definitions

* `WeierstrassCurve.variableChangePointEquiv`: additive group equivalence between the affine
  points of `C • W` and those of `W`, whose action on affine points is given by
  `WeierstrassCurve.variableChangePointEquiv_some`.

## Main results

* `WeierstrassCurve.variableChange_equation_iff`: characterizes `(C • W).toAffine.Equation x y`
  in terms of `W.toAffine.Equation` at `(C.u ^ 2 * x + C.r, C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)`.
* `WeierstrassCurve.variableChange_nonsingular_iff`: characterizes
  `(C • W).toAffine.Nonsingular x y` in terms of `W.toAffine.Nonsingular` at
  `(C.u ^ 2 * x + C.r, C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 15.2.1.
-/

section

namespace WeierstrassCurve

variable {F : Type*} [Field F]

/-- An affine point `(x, y)` satisfies the equation of `C • W` if and only if
`(C.u ^ 2 * x + C.r, C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)` satisfies `W`. -/
theorem variableChange_equation_iff (C : VariableChange F) (W : WeierstrassCurve F)
    (x y : F) :
    (C • W).toAffine.Equation x y ↔
      W.toAffine.Equation (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  simp only [Affine.equation_iff]
  change y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y =
      x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆ ↔
    (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) ^ 2 +
        W.a₁ * (C.u ^ 2 * x + C.r) * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) +
        W.a₃ * (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) =
      (C.u ^ 2 * x + C.r) ^ 3 + W.a₂ * (C.u ^ 2 * x + C.r) ^ 2 +
        W.a₄ * (C.u ^ 2 * x + C.r) + W.a₆
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor <;> intro h
  · have h6 := congr_arg ((C.u : F) ^ 6 * ·) h
    field_simp at h6
    linear_combination h6
  · field_simp
    linear_combination h

private lemma variableChange_polynomialY (C : VariableChange F) (W : WeierstrassCurve F)
    (x y : F) :
    (C • W).toAffine.polynomialY.evalEval x y =
      (C.u : F)⁻¹ ^ 3 *
        W.toAffine.polynomialY.evalEval (C.u ^ 2 * x + C.r)
          (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.evalEval_polynomialY]
  dsimp only [WeierstrassCurve.toAffine]
  simp only [variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp; ring

private lemma variableChange_polynomialX (C : VariableChange F) (W : WeierstrassCurve F)
    (x y : F) :
    (C • W).toAffine.polynomialX.evalEval x y =
      (C.u : F)⁻¹ ^ 4 *
        (W.toAffine.polynomialX.evalEval (C.u ^ 2 * x + C.r)
            (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) +
          C.s * W.toAffine.polynomialY.evalEval (C.u ^ 2 * x + C.r)
            (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  dsimp only [WeierstrassCurve.toAffine]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄, Units.val_inv_eq_inv_val]
  field_simp; ring

/-- An affine point `(x, y)` is nonsingular on `C • W` if and only if
`(C.u ^ 2 * x + C.r, C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)` is nonsingular on `W`. -/
theorem variableChange_nonsingular_iff (C : VariableChange F) (W : WeierstrassCurve F)
    (x y : F) :
    (C • W).toAffine.Nonsingular x y ↔
      W.toAffine.Nonsingular (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.Nonsingular, variableChange_equation_iff, variableChange_polynomialX,
    variableChange_polynomialY]
  refine and_congr_right fun _ ↦ ?_
  by_cases hY : W.toAffine.polynomialY.evalEval (↑C.u ^ 2 * x + C.r)
      (↑C.u ^ 3 * y + ↑C.u ^ 2 * C.s * x + C.t) = 0 <;>
    simp [hY]

private lemma variableChange_negY (C : VariableChange F) (W : WeierstrassCurve F) (x y : F) :
    C.u ^ 3 * (C • W).toAffine.negY x y + C.u ^ 2 * C.s * x + C.t =
      W.toAffine.negY (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  dsimp only [Affine.negY, WeierstrassCurve.toAffine]
  simp only [variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp; ring

private lemma variableChange_eq_and_negY_iff (C : VariableChange F) (W : WeierstrassCurve F)
    (x₁ x₂ y₁ y₂ : F) :
    (C.u ^ 2 * x₁ + C.r = C.u ^ 2 * x₂ + C.r ∧
        C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t =
          W.toAffine.negY (C.u ^ 2 * x₂ + C.r)
            (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₂ + C.t)) ↔
      (x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  constructor
  · rintro ⟨hx, hy⟩
    have hx' : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel hx)
    refine ⟨hx', ?_⟩
    subst hx'
    rw [← variableChange_negY] at hy
    exact mul_left_cancel₀ (pow_ne_zero 3 hu) (add_right_cancel (add_right_cancel hy))
  · rintro ⟨rfl, hy⟩
    exact ⟨rfl, by rw [hy, variableChange_negY]⟩

private lemma variableChange_slope [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F)
    {x₁ x₂ y₁ y₂ : F} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope x₁ x₂ y₁ y₂ =
      C.u⁻¹ * (W.toAffine.slope (C.u ^ 2 * x₁ + C.r) (C.u ^ 2 * x₂ + C.r)
        (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t)
        (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₂ + C.t) - C.s) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hxy' := mt (variableChange_eq_and_negY_iff C W x₁ x₂ y₁ y₂).mp hxy
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun h ↦ hxy ⟨hx, h⟩
    obtain ⟨rfl, rfl⟩ : x₁ = x₂ ∧ y₁ = y₂ := ⟨hx, Affine.Y_eq_of_Y_ne h₁ h₂ hx hy⟩
    have hy' : C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t ≠
        W.toAffine.negY (C.u ^ 2 * x₁ + C.r) (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) :=
      fun h ↦ hxy' ⟨rfl, h⟩
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl hy, Affine.slope_of_Y_ne_eq_evalEval rfl hy',
      variableChange_polynomialX, variableChange_polynomialY, Units.val_inv_eq_inv_val]
    have hpy : W.toAffine.polynomialY.evalEval (C.u ^ 2 * x₁ + C.r)
        (C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t) ≠ 0 := fun h0 => hy' <| by
      rw [Affine.evalEval_polynomialY] at h0
      dsimp only [Affine.negY, WeierstrassCurve.toAffine] at h0 ⊢
      linear_combination h0
    generalize W.toAffine.polynomialX.evalEval _ _ = px,
      W.toAffine.polynomialY.evalEval _ _ = py at hpy ⊢
    field_simp; ring
  · have hx' : (C.u : F) ^ 2 * x₁ + C.r ≠ C.u ^ 2 * x₂ + C.r :=
      fun h ↦ hx (mul_left_cancel₀ (pow_ne_zero 2 hu) (add_right_cancel h))
    rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne hx', Units.val_inv_eq_inv_val,
      show (↑C.u ^ 2 * x₁ + C.r) - (↑C.u ^ 2 * x₂ + C.r) = ↑C.u ^ 2 * (x₁ - x₂) by ring]
    have := sub_ne_zero_of_ne hx
    field_simp; ring

/-- The additive group equivalence `(C • W).toAffine.Point ≃+ W.toAffine.Point` sending
`(x, y) ↦ (C.u ^ 2 * x + C.r, C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)` and `0 ↦ 0`. -/
def variableChangePointEquiv [DecidableEq F] (C : VariableChange F) (W : WeierstrassCurve F) :
    (C • W).toAffine.Point ≃+ W.toAffine.Point where
  toFun
    | 0 => 0
    | .some x y h =>
      .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        ((variableChange_nonsingular_iff C W x y).mp h)
  invFun
    | 0 => 0
    | .some x y h =>
      .some (C.u⁻¹ ^ 2 * (x - C.r))
        (C.u⁻¹ ^ 3 * (y - C.u ^ 2 * C.s * (C.u⁻¹ ^ 2 * (x - C.r)) - C.t))
        ((variableChange_nonsingular_iff C W _ _).mpr <| by
          have hu : (C.u : F) ≠ 0 := C.u.ne_zero
          simp only [Units.val_inv_eq_inv_val]
          convert h using 2 <;> field_simp <;> ring)
  left_inv := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [Affine.Point.some.injEq, Units.val_inv_eq_inv_val]
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      constructor <;> field_simp <;> ring
  right_inv := by
    rintro (_ | ⟨x, y, h⟩)
    · rfl
    · simp only [Affine.Point.some.injEq, Units.val_inv_eq_inv_val]
      have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      constructor <;> field_simp <;> ring
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · rfl
    · rfl
    · have hu : (C.u : F) ≠ 0 := C.u.ne_zero
      by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
      · rcases hxy with ⟨rfl, hy⟩
        rw [Affine.Point.add_of_Y_eq rfl hy]
        have hy' : C.u ^ 3 * y₁ + C.u ^ 2 * C.s * x₁ + C.t =
            W.toAffine.negY (C.u ^ 2 * x₁ + C.r) (C.u ^ 3 * y₂ + C.u ^ 2 * C.s * x₁ + C.t) := by
          rw [hy, variableChange_negY]
        exact (Affine.Point.add_of_Y_eq rfl hy').symm
      · have hxy' := mt (variableChange_eq_and_negY_iff C W x₁ x₂ y₁ y₂).mp hxy
        rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
        simp only [Affine.Point.some.injEq]
        rw [variableChange_slope C W h₁.1 h₂.1 hxy]
        simp only [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
        change (↑C.u ^ 2 * ((↑C.u⁻¹ * (W.toAffine.slope _ _ _ _ - C.s)) ^ 2 +
            (C • W).a₁ * (↑C.u⁻¹ * (W.toAffine.slope _ _ _ _ - C.s)) -
            (C • W).a₂ - x₁ - x₂) + C.r = _) ∧ _
        simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃,
          Units.val_inv_eq_inv_val]
        constructor <;> field_simp <;> ring

/-- Explicit coordinate formula for `WeierstrassCurve.variableChangePointEquiv` on affine
points. -/
theorem variableChangePointEquiv_some [DecidableEq F] (C : VariableChange F)
    (W : WeierstrassCurve F) {x y : F} (h : (C • W).toAffine.Nonsingular x y) :
    variableChangePointEquiv C W (.some x y h) =
      .some (C.u ^ 2 * x + C.r) (C.u ^ 3 * y + C.u ^ 2 * C.s * x + C.t)
        ((variableChange_nonsingular_iff C W x y).mp h) := by
  rfl

end WeierstrassCurve

end

-- ===== PointCount.lean =====

/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

/-!
# Point counts of Weierstrass curves over finite fields

Over a finite field `F` of odd characteristic, completing the square turns the equation of a
Weierstrass curve `W` into `Y² = g(X)` with the monic cubic
`g = X³ + (b₂/4) X² + (b₄/2) X + b₆/4`. The fibre of the affine curve over `x` then has
`1 + χ(g(x))` points, where `χ` is the quadratic character of `F`, and summing over `x` gives
`#E(F) = q + 1 + ∑ₓ χ(g(x))` for `q = #F`.

## Main definitions

* `WeierstrassCurve.cubicPoly α β γ`: the monic cubic `X³ + α X² + β X + γ`.
* `WeierstrassCurve.ofCubic α β γ`: the Weierstrass curve `Y² = X³ + α X² + β X + γ`.
* `WeierstrassCurve.cubicCharSum α β γ`: the character sum `∑ₓ χ(x³ + α x² + β x + γ)`.

## Main results

* `WeierstrassCurve.Affine.natCard_point_eq_one_add_equation`: for `Δ ≠ 0`, the points are the
  point at infinity and the affine solutions of the Weierstrass equation.
* `WeierstrassCurve.Δ_ofCubic`: completing the square preserves the discriminant.
* `WeierstrassCurve.natCard_fiber`: the fibre over `x` has `1 + χ(g(x))` points.
* `WeierstrassCurve.natCard_point_eq`: `#E(F) = q + 1 + ∑ₓ χ(g(x))`.
* `WeierstrassCurve.natCard_point_zmod_two`: over `ZMod 2` there are between `1` and `5` points.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 9.3.4:
  Example 9.69 (p. 346) counts the points of `y² = f(x)` over `ℤ_p` through quadratic residues.
-/

section

noncomputable section

open Polynomial

namespace WeierstrassCurve

/-! ### Finiteness and the point count -/

namespace Affine

variable {R : Type*} [CommRing R] [Finite R] (W : Affine R)

/-- The points of a Weierstrass curve over a finite ring form a finite type. -/
instance : Finite W.Point :=
  @Finite.of_equiv _ _ (inferInstanceAs (Finite (Option _))) W.nonsingularPointEquiv.symm

/-- The number of points is one (the point at infinity) plus the number of nonsingular affine
points. -/
theorem natCard_point_eq_one_add_nonsingular :
    Nat.card W.Point = 1 + Nat.card {xy : R × R // W.Nonsingular xy.1 xy.2} := by
  rw [Nat.card_congr W.nonsingularPointEquiv, add_comm]
  exact Finite.card_option

/-- For `Δ ≠ 0`, the number of points is one plus the number of affine solutions of the
Weierstrass equation. -/
theorem natCard_point_eq_one_add_equation (hΔ : W.Δ ≠ 0) :
    Nat.card W.Point = 1 + Nat.card {xy : R × R // W.Equation xy.1 xy.2} := by
  rw [natCard_point_eq_one_add_nonsingular]
  exact congrArg _ (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    (equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm))

end Affine

/-! ### Curves `Y² = g(X)` for a monic cubic `g` -/

section Cubic

variable {R : Type*} [CommRing R]

/-- The monic cubic `X³ + α X² + β X + γ`. -/
def cubicPoly (α β γ : R) : R[X] := X ^ 3 + C α * X ^ 2 + C β * X + C γ

/-- The Weierstrass curve `Y² = X³ + α X² + β X + γ`. -/
def ofCubic (α β γ : R) : WeierstrassCurve R := ⟨0, α, 0, β, γ⟩

variable (α β γ : R)

@[simp] lemma ofCubic_a₁ : (ofCubic α β γ).a₁ = 0 := rfl
@[simp] lemma ofCubic_a₂ : (ofCubic α β γ).a₂ = α := rfl
@[simp] lemma ofCubic_a₃ : (ofCubic α β γ).a₃ = 0 := rfl
@[simp] lemma ofCubic_a₄ : (ofCubic α β γ).a₄ = β := rfl
@[simp] lemma ofCubic_a₆ : (ofCubic α β γ).a₆ = γ := rfl

lemma eval_cubicPoly (x : R) :
    (cubicPoly α β γ).eval x = x ^ 3 + α * x ^ 2 + β * x + γ := by
  simp [cubicPoly]

lemma monic_cubicPoly : (cubicPoly α β γ).Monic := by
  unfold cubicPoly
  monicity!

variable [Nontrivial R]

lemma natDegree_cubicPoly : (cubicPoly α β γ).natDegree = 3 := by
  unfold cubicPoly
  compute_degree!

lemma cubicPoly_ne_zero : cubicPoly α β γ ≠ 0 :=
  (monic_cubicPoly α β γ).ne_zero

end Cubic

/-- The character sum `∑ₓ χ(x³ + α x² + β x + γ)` of the quadratic character `χ` of `F`. -/
def cubicCharSum {F : Type*} [Field F] [Fintype F] [DecidableEq F] (α β γ : F) : ℤ :=
  ∑ x : F, quadraticChar F ((cubicPoly α β γ).eval x)

/-! ### Completing the square -/

section CompleteSquare

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

private lemma four_ne_zero_of_two (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := by
  rw [show (4 : F) = 2 * 2 by norm_num]
  exact mul_ne_zero h2 h2

private lemma ofCubic_b₂ (h2 : (2 : F) ≠ 0) :
    (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).b₂ = W.b₂ := by
  have := four_ne_zero_of_two h2
  simp only [b₂, ofCubic_a₁, ofCubic_a₂]
  field_simp
  ring

private lemma ofCubic_b₄ (h2 : (2 : F) ≠ 0) :
    (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).b₄ = W.b₄ := by
  simp only [b₄, ofCubic_a₁, ofCubic_a₃, ofCubic_a₄]
  field_simp
  ring

private lemma ofCubic_b₆ (h2 : (2 : F) ≠ 0) :
    (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).b₆ = W.b₆ := by
  have := four_ne_zero_of_two h2
  simp only [b₆, ofCubic_a₃, ofCubic_a₆]
  field_simp
  ring

private lemma ofCubic_b₈ (h2 : (2 : F) ≠ 0) :
    (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).b₈ = W.b₈ := by
  have h4 := four_ne_zero_of_two h2
  have hb8 : W.b₈ = (W.b₂ * W.b₆ - W.b₄ ^ 2) / 4 := by
    rw [eq_div_iff h4, mul_comm]
    exact W.b_relation
  rw [hb8]
  simp only [b₈, ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆]
  field_simp
  ring

/-- Completing the square preserves the discriminant: when `2 ≠ 0`, the curve
`Y² = X³ + (b₂/4) X² + (b₄/2) X + b₆/4` has the discriminant of `W`. -/
theorem Δ_ofCubic (h2 : (2 : F) ≠ 0) : (ofCubic (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).Δ = W.Δ := by
  rw [Δ, Δ, ofCubic_b₂ W h2, ofCubic_b₄ W h2, ofCubic_b₆ W h2, ofCubic_b₈ W h2]

/-- Completing the square: `W.Equation x y ↔ (2y + a₁x + a₃)² = 4 g(x)` with
`g = X³ + (b₂/4) X² + (b₄/2) X + b₆/4`. -/
lemma equation_iff_sq_eq (h2 : (2 : F) ≠ 0) (x y : F) :
    W.toAffine.Equation x y ↔
      (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * (cubicPoly (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).eval x := by
  have h4 := four_ne_zero_of_two h2
  have hg : 4 * (cubicPoly (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).eval x =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
    rw [eval_cubicPoly]
    field_simp
    ring
  rw [Affine.equation_iff, hg]
  simp only [b₂, b₄, b₆]
  constructor
  · intro h
    linear_combination 4 * h
  · intro h
    apply mul_left_cancel₀ h4
    linear_combination h

end CompleteSquare

/-! ### The point count -/

section Count

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of square roots of `a` is `1 + χ(a)`. -/
private lemma natCard_sqrts (hF : ringChar F ≠ 2) (a : F) :
    (Nat.card {z : F // z ^ 2 = a} : ℤ) = 1 + quadraticChar F a := by
  have h := quadraticChar_card_sqrts hF a
  rwa [← Nat.card_eq_card_toFinset, add_comm] at h

/-- The fibre of the affine curve over `x` has `1 + χ(g(x))` points, where
`g = X³ + (b₂/4) X² + (b₄/2) X + b₆/4`. -/
theorem natCard_fiber (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) (x : F) :
    (Nat.card {y : F // W.toAffine.Equation x y} : ℤ) =
      1 + quadraticChar F ((cubicPoly (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).eval x) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have e : {y : F // W.toAffine.Equation x y} ≃
      {z : F // z ^ 2 = 4 * (cubicPoly (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)).eval x} :=
    Equiv.subtypeEquiv ((Equiv.mulLeft₀ (2 : F) h2).trans (Equiv.addRight (W.a₁ * x + W.a₃)))
      fun y ↦ by
        rw [equation_iff_sq_eq W h2, add_assoc]
        exact Iff.rfl
  rw [Nat.card_congr e, natCard_sqrts hF, map_mul, show (4 : F) = 2 ^ 2 by norm_num,
    quadraticChar_sq_one' h2, one_mul]

/-- The number of affine solutions of the Weierstrass equation is `q + ∑ₓ χ(g(x))`. -/
theorem natCard_equation (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) :
    (Nat.card {xy : F × F // W.toAffine.Equation xy.1 xy.2} : ℤ) =
      Fintype.card F + cubicCharSum (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4) := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦ W.toAffine.Equation x y),
    Nat.card_sigma, Nat.cast_sum]
  simp only [natCard_fiber hF, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, cubicCharSum]

/-- **Point count.** An elliptic curve over a finite field `F` of odd characteristic has
`q + 1 + ∑ₓ χ(g(x))` points, where `g = X³ + (b₂/4) X² + (b₄/2) X + b₆/4`. -/
theorem natCard_point_eq (hF : ringChar F ≠ 2) (W : WeierstrassCurve F) [W.IsElliptic] :
    (Nat.card W.toAffine.Point : ℤ) =
      Fintype.card F + 1 + cubicCharSum (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4) := by
  rw [W.toAffine.natCard_point_eq_one_add_equation W.isUnit_Δ.ne_zero, Nat.cast_add,
    natCard_equation hF]
  ring

end Count

/-- Over `ZMod 2` every Weierstrass curve has between `1` and `5` points. -/
theorem natCard_point_zmod_two (W : WeierstrassCurve (ZMod 2)) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 5 := by
  have h := Finite.card_subtype_le fun xy : ZMod 2 × ZMod 2 ↦ W.toAffine.Nonsingular xy.1 xy.2
  rw [Nat.card_prod, Nat.card_zmod] at h
  rw [W.toAffine.natCard_point_eq_one_add_nonsingular]
  omega

end WeierstrassCurve

end
end

-- ===== ManinHeight.lean =====

/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

/-!
# Heights of primitive polynomial triples

Manin's proof of Hasse's bound measures points of a quadratic twist by degrees of polynomial
triples. A triple `w : Fin 3 → k[X]` is primitive if no prime divides all three components, and
its height is the largest degree of a component. Proportional primitive triples have the same
height; the symmetric product of two coprime pairs is primitive, of height the sum of the
heights of the pairs; and the add-sub map of an elliptic curve over `k`, applied to a primitive
triple over `k[X]`, gives a primitive triple of twice the height.

## Main definitions

* `WeierstrassCurve.Manin.IsPrimTriple`: no prime divides all three components.
* `WeierstrassCurve.Manin.hgt`: the largest degree of a component.
* `WeierstrassCurve.Manin.sym2Pair`: the symmetric product `(r r', r s' + s r', s s')`.

## Main results

* `WeierstrassCurve.Manin.hgt_eq_of_smul_eq`: proportional primitive triples have equal heights.
* `WeierstrassCurve.Manin.isPrim_sym2Pair`, `WeierstrassCurve.Manin.hgt_sym2Pair`: the
  symmetric product of coprime pairs.
* `WeierstrassCurve.Manin.isPrim_addSubMap`, `WeierstrassCurve.Manin.hgt_addSubMap`: the add-sub
  map preserves primitivity and doubles the height.

## Implementation notes

This file, `ManinTwist` and `Hasse` adapt Manin's elementary proof of Hasse's bound
[Manin1956]. His §2 (pp. 675–676) follows the heights of a sequence of points on the twist,
obtained from the Frobenius point by adding multiples of the generic point, shows that they satisfy
the recurrence `d (n + 1) + d (n - 1) = 2 d n + 2`, and solves it in closed form. His Lemma 2
(p. 676) is the cancellation count that brings the number of solutions into the height. The Lean
development follows this plan but is not a literal transcription:

* **The recurrence.** It is the parallelogram law `WeierstrassCurve.Manin.parallelogram`. That law
  comes from conjugating Mathlib's add-sub map identity on the twist (`ManinTwist`) and comparing
  heights of primitive triples (this file), rather than from Manin's own computation.
* **The sequence index.** The closed form `WeierstrassCurve.Manin.d_P₁_sub_zsmul_P₀` is stated for
  `P₁ - n • P₀`, with `P₁` the Frobenius point and `P₀` the generic point. Manin's sequence adds
  the generic point, so his index corresponds to `-n`.
* **The cancellation count.** Lemma 2 corresponds to `WeierstrassCurve.Manin.d_P₁_sub_P₀`: the
  reduced denominator of `x(P₁ - P₀) / D` is `∏_c (T - c)^(1 + χ(g(c)))`, of degree `q + S`.
* **Affine points and the point at infinity.** Manin counts the solutions of the congruence
  `y² ≡ g(x)`, which are the affine points; there are `q + S` of them
  (`WeierstrassCurve.natCard_equation`). The Lean endpoints count `W.toAffine.Point`, which also
  contains the point at infinity, so `#E(F) = q + 1 + S` (`WeierstrassCurve.natCard_point_eq`).
* **The quadratic term and characteristic three.** Manin works with a cubic without an `x²` term,
  and removing that term needs `3` to be invertible. Here `g = X³ + α X² + β X + γ` keeps the
  quadratic term, so only odd characteristic is needed (to complete the square), and
  characteristic three is included.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], Izv. Akad. Nauk SSSR
  Ser. Mat. 20:5 (1956), pp. 673–678: §2 (pp. 675–676) and Lemma 2 (p. 676).
* Hasse's bound is Theorem 9.72 of
  [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020] (p. 351), which
  states it without proof.
-/

section

noncomputable section

open Polynomial

namespace WeierstrassCurve

/-- `addSubMap` commutes with base change of the curve. -/
lemma addSubMap_map {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)
    (f : R →+* S) (i : Fin 3) :
    (W.map f).addSubMap i = MvPolynomial.map f (W.addSubMap i) := by
  fin_cases i <;> simp [addSubMap, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]

namespace Manin

variable {k : Type*} [Field k]

/-- A triple over `k[X]` is primitive if no prime divides all three components. -/
def IsPrimTriple (w : Fin 3 → k[X]) : Prop := ∀ π : k[X], Prime π → ¬ ∀ i, π ∣ w i

/-- The height of a triple over `k[X]`: the largest degree of a component. -/
def hgt (w : Fin 3 → k[X]) : ℕ := Finset.univ.sup fun i ↦ (w i).natDegree

/-- The symmetric product `(r r', r s' + s r', s s')` of the pairs `(r, s)` and `(r', s')`. -/
def sym2Pair (r s r' s' : k[X]) : Fin 3 → k[X] := ![r * r', r * s' + s * r', s * s']

/-! ### The height of a triple -/

lemma natDegree_le_hgt (w : Fin 3 → k[X]) (i : Fin 3) : (w i).natDegree ≤ hgt w :=
  Finset.le_sup (f := fun i ↦ (w i).natDegree) (Finset.mem_univ i)

lemma hgt_le_iff {w : Fin 3 → k[X]} {n : ℕ} : hgt w ≤ n ↔ ∀ i, (w i).natDegree ≤ n := by
  simp [hgt, Finset.sup_le_iff]

lemma exists_natDegree_eq_hgt (w : Fin 3 → k[X]) : ∃ i, (w i).natDegree = hgt w := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i ↦ (w i).natDegree)
  exact ⟨i, hi.symm⟩

lemma hgt_eq_of_le_of_le {w : Fin 3 → k[X]} {n : ℕ} (hle : ∀ i, (w i).natDegree ≤ n)
    (hge : ∃ i, n ≤ (w i).natDegree) : hgt w = n := by
  obtain ⟨i, hi⟩ := hge
  exact le_antisymm (hgt_le_iff.2 hle) (hi.trans (natDegree_le_hgt w i))

/-! ### Primitive triples -/

/-- A triple is primitive iff every common divisor of its components is a unit. -/
lemma isPrimTriple_iff {w : Fin 3 → k[X]} :
    IsPrimTriple w ↔ ∀ d : k[X], (∀ i, d ∣ w i) → IsUnit d := by
  refine ⟨fun hw d hd ↦ ?_, fun h π hπ hdvd ↦ hπ.not_isUnit (h π hdvd)⟩
  by_contra hu
  rcases eq_or_ne d 0 with rfl | h0
  · exact hw X prime_X fun i ↦ (zero_dvd_iff.1 (hd i)) ▸ dvd_zero X
  · obtain ⟨π, hπ, hπd⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
    exact hw π hπ.prime fun i ↦ hπd.trans (hd i)

private lemma natDegree_mul_of_isUnit {a : k[X]} (ha : IsUnit a) (p : k[X]) :
    (a * p).natDegree = p.natDegree := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.1 ha
  exact natDegree_C_mul hr.ne_zero

/-- Primitive triples that are proportional over `RatFunc k` have the same height. -/
theorem hgt_eq_of_smul_eq {v w : Fin 3 → k[X]} (hv : IsPrimTriple v) (hw : IsPrimTriple w)
    {t : RatFunc k} (h : t • (fun i ↦ algebraMap k[X] (RatFunc k) (v i)) =
      fun i ↦ algebraMap k[X] (RatFunc k) (w i)) :
    hgt v = hgt w := by
  have hb : algebraMap k[X] (RatFunc k) t.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 t.denom_ne_zero
  have hab : IsCoprime t.num t.denom := RatFunc.isCoprime_num_denom t
  have key (i) : t.num * v i = t.denom * w i := by
    have hi := congrFun h i
    rw [Pi.smul_apply, smul_eq_mul, ← RatFunc.num_div_denom t, div_mul_eq_mul_div,
      div_eq_iff hb, mul_comm _ (algebraMap _ _ t.denom), ← map_mul, ← map_mul] at hi
    exact RatFunc.algebraMap_injective k hi
  have hbu : IsUnit t.denom := isPrimTriple_iff.1 hv _ fun i ↦
    hab.symm.dvd_of_dvd_mul_left ⟨_, key i⟩
  have hau : IsUnit t.num := isPrimTriple_iff.1 hw _ fun i ↦
    hab.dvd_of_dvd_mul_left ⟨_, (key i).symm⟩
  have hdeg (i) : (v i).natDegree = (w i).natDegree := by
    rw [← natDegree_mul_of_isUnit hau, key i, natDegree_mul_of_isUnit hbu]
  simp_rw [hgt, hdeg]

/-! ### The symmetric product of two coprime pairs -/

private lemma not_prime_dvd_sym2Pair_of_dvd_left {r s r' s' π : k[X]} (h : IsCoprime r s)
    (h' : IsCoprime r' s') (hπ : Prime π) (hr : π ∣ r) (h₁ : π ∣ r * s' + s * r')
    (h₂ : π ∣ s * s') : False := by
  have hs : ¬ π ∣ s := fun hs ↦ hπ.not_isUnit (h.isUnit_of_dvd' hr hs)
  have hs' : π ∣ s' := (hπ.dvd_or_dvd h₂).resolve_left hs
  have hsr' : π ∣ s * r' := (dvd_add_right (dvd_mul_of_dvd_left hr s')).1 h₁
  exact hπ.not_isUnit (h'.isUnit_of_dvd' ((hπ.dvd_or_dvd hsr').resolve_left hs) hs')

/-- The symmetric product of two coprime pairs is primitive. -/
theorem isPrim_sym2Pair {r s r' s' : k[X]} (h : IsCoprime r s) (h' : IsCoprime r' s') :
    IsPrimTriple (sym2Pair r s r' s') := by
  intro π hπ hdvd
  rcases hπ.dvd_or_dvd (hdvd 0) with hr | hr'
  · exact not_prime_dvd_sym2Pair_of_dvd_left h h' hπ hr (hdvd 1) (hdvd 2)
  · -- the symmetric product is symmetric in the two pairs
    refine not_prime_dvd_sym2Pair_of_dvd_left h' h hπ hr' ?_ ?_
    · rw [show r' * s + s' * r = r * s' + s * r' by ring]
      exact hdvd 1
    · rw [mul_comm]
      exact hdvd 2

/-- For a coprime pair, a coefficient at `max (deg r) (deg s)` is nonzero. -/
private lemma coeff_max_ne_zero {r s : k[X]} (h : IsCoprime r s) :
    r.coeff (max r.natDegree s.natDegree) ≠ 0 ∨ s.coeff (max r.natDegree s.natDegree) ≠ 0 := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact .inl (by simpa using mt leadingCoeff_eq_zero.1 (isCoprime_zero_right.1 h).ne_zero)
  rcases le_or_gt r.natDegree s.natDegree with hle | hlt
  · right
    rw [max_eq_right hle]
    exact mt leadingCoeff_eq_zero.1 hs
  · left
    rw [max_eq_left hlt.le]
    exact mt leadingCoeff_eq_zero.1 fun hr ↦ by simp [hr] at hlt

/-- The product of two nonzero linear forms `(a Z + b)(a' Z + b')` is nonzero. -/
private lemma coeffs_mul_ne_zero {a b a' b' : k} (h : a ≠ 0 ∨ b ≠ 0) (h' : a' ≠ 0 ∨ b' ≠ 0) :
    a * a' ≠ 0 ∨ a * b' + b * a' ≠ 0 ∨ b * b' ≠ 0 := by
  by_contra! hc
  obtain ⟨h0, h1, h2⟩ := hc
  rcases h with h | h <;> rcases h' with h' | h' <;> simp_all

/-- The height of the symmetric product of two coprime pairs is the sum of their heights. -/
theorem hgt_sym2Pair {r s r' s' : k[X]} (h : IsCoprime r s) (h' : IsCoprime r' s') :
    hgt (sym2Pair r s r' s') =
      max r.natDegree s.natDegree + max r'.natDegree s'.natDegree := by
  set n := max r.natDegree s.natDegree
  set n' := max r'.natDegree s'.natDegree
  have hr : r.natDegree ≤ n := le_max_left _ _
  have hs : s.natDegree ≤ n := le_max_right _ _
  have hr' : r'.natDegree ≤ n' := le_max_left _ _
  have hs' : s'.natDegree ≤ n' := le_max_right _ _
  have hmul {p q : k[X]} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n') :
      (p * q).natDegree ≤ n + n' := natDegree_mul_le.trans (add_le_add hp hq)
  refine hgt_eq_of_le_of_le (fun i ↦ ?_) ?_
  · fin_cases i
    exacts [hmul hr hr', natDegree_add_le_of_degree_le (hmul hr hs') (hmul hs hr'), hmul hs hs']
  · rcases coeffs_mul_ne_zero (coeff_max_ne_zero h) (coeff_max_ne_zero h') with h0 | h1 | h2
    · exact ⟨0, le_natDegree_of_ne_zero ((coeff_mul_add_eq_of_natDegree_le hr hr').symm ▸ h0)⟩
    · have h1' : (r * s' + s * r').coeff (n + n') ≠ 0 := by
        rwa [coeff_add, coeff_mul_add_eq_of_natDegree_le hr hs',
          coeff_mul_add_eq_of_natDegree_le hs hr']
      exact ⟨1, le_natDegree_of_ne_zero h1'⟩
    · exact ⟨2, le_natDegree_of_ne_zero ((coeff_mul_add_eq_of_natDegree_le hs hs').symm ▸ h2)⟩

/-! ### The add-sub map doubles the height -/

/-- A homogeneous polynomial of degree `n` over `k`, evaluated at a triple over `k[X]`, has
degree at most `n * hgt w`. -/
private lemma natDegree_eval₂_C_le {P : MvPolynomial (Fin 3) k} {n : ℕ} (hP : P.IsHomogeneous n)
    (w : Fin 3 → k[X]) : (MvPolynomial.eval₂ C w P).natDegree ≤ n * hgt w := by
  rw [MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun d hd ↦
    (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (w i ^ d i).natDegree ≤ ∑ i, d i * hgt w :=
        Finset.sum_le_sum fun i _ ↦
          natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_le_hgt w i))
    _ = n * hgt w := by
        rw [← Finset.sum_mul, hP.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply,
          Finsupp.degree_eq_sum]

/-- The coefficient at `T ^ (n * H)` of a homogeneous polynomial of degree `n` over `k`,
evaluated at a triple of polynomials of degree at most `H`, is its value at the coefficients at
`T ^ H`. -/
private lemma coeff_eval₂_C_of_isHomogeneous {P : MvPolynomial (Fin 3) k} {n : ℕ}
    (hP : P.IsHomogeneous n) {w : Fin 3 → k[X]} {H : ℕ} (hw : ∀ i, (w i).natDegree ≤ H) :
    (MvPolynomial.eval₂ C w P).coeff (n * H) =
      MvPolynomial.eval (fun i ↦ (w i).coeff H) P := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval_eq', finsetSum_coeff]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hn : n = ∑ i, d i := by
    rw [hP.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum]
  have hp (i) : (w i ^ d i).natDegree ≤ d i * H :=
    natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hw i))
  rw [coeff_C_mul, Fin.prod_univ_three, Fin.prod_univ_three, hn, Fin.sum_univ_three, add_mul,
    add_mul, coeff_mul_add_eq_of_natDegree_le (natDegree_mul_le.trans (add_le_add (hp 0) (hp 1)))
      (hp 2), coeff_mul_add_eq_of_natDegree_le (hp 0) (hp 1), coeff_pow_of_natDegree_le (hw 0),
    coeff_pow_of_natDegree_le (hw 1), coeff_pow_of_natDegree_le (hw 2)]

/-- The coefficients at `T ^ hgt w` of a primitive triple are not all zero. -/
private lemma coeff_hgt_ne_zero {w : Fin 3 → k[X]} (hw : IsPrimTriple w) :
    (fun i ↦ (w i).coeff (hgt w)) ≠ 0 := by
  intro h0
  obtain ⟨i, hi⟩ := exists_natDegree_eq_hgt w
  have hwi : w i = 0 := leadingCoeff_eq_zero.1 (by simpa [leadingCoeff, hi] using congrFun h0 i)
  have hH : hgt w = 0 := by simp [← hi, hwi]
  refine hw X prime_X fun j ↦ ?_
  rw [eq_C_of_natDegree_le_zero ((natDegree_le_hgt w j).trans hH.le), ← hH, congrFun h0 j]
  simp

/-- The add-sub map of `E.map C` sends primitive triples to primitive triples. -/
theorem isPrim_addSubMap (E : WeierstrassCurve k) (hΔ : E.Δ ≠ 0) {w : Fin 3 → k[X]}
    (hw : IsPrimTriple w) :
    IsPrimTriple fun j ↦ MvPolynomial.eval w ((E.map C).addSubMap j) := by
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  intro π hπ hdvd
  refine hw π hπ fun i ↦ hπ.dvd_of_dvd_pow (n := 4) ?_
  rw [← addSubMapCoeff_condition (E.map C) w i]
  exact Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right (hdvd j) _

/-- The add-sub map of `E.map C` doubles the height of a primitive triple. -/
theorem hgt_addSubMap (E : WeierstrassCurve k) (hΔ : E.Δ ≠ 0) {w : Fin 3 → k[X]}
    (hw : IsPrimTriple w) :
    hgt (fun j ↦ MvPolynomial.eval w ((E.map C).addSubMap j)) = 2 * hgt w := by
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.2 hΔ⟩
  simp_rw [addSubMap_map, MvPolynomial.eval_map]
  refine hgt_eq_of_le_of_le (fun j ↦ natDegree_eval₂_C_le (isHomogeneous_addSubMap E j) w) ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (addSubMap_ne_zero E (coeff_hgt_ne_zero hw))
  rw [← coeff_eval₂_C_of_isHomogeneous (isHomogeneous_addSubMap E j) (natDegree_le_hgt w)] at hj
  exact ⟨j, le_natDegree_of_ne_zero hj⟩

end Manin

end WeierstrassCurve

end
end

-- ===== ManinTwist.lean =====

/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

/-!
# The quadratic twist and Manin's parallelogram law

Let `g = X³ + α X² + β X + γ` over a field `k` and `D = g(T) ∈ k[T]`. The curve
`Y² = X³ + α D X² + β D² X + γ D³` over `k(T)` is the quadratic twist of `Y² = g(X)` by `D`:
`(x, y) ↦ (x / D, y / D²)` identifies it with `D Y² = g(X)`, which contains the generic point
`P₀ = (D T, D²)`. Manin's height of a point is `d P = max (deg r) (deg s)` where `x(P) / D = r / s`
in lowest terms (and `d 0 = 0`). It satisfies the exact parallelogram law
`d (P + Q) + d (P - Q) = 2 d P + 2 d Q`. The proof conjugates Stoll's identity
`WeierstrassCurve.Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x` on the twist by
`Λ = diag(1, D, D²)`, which turns it into the add-sub map of `Y² = g(X)` applied to primitive
triples over `k[T]`, and then compares heights.

## Main definitions

* `WeierstrassCurve.Manin.twistPoly`, `WeierstrassCurve.Manin.twist`: the twist over `k[T]` and
  over `k(T)`.
* `WeierstrassCurve.Manin.P₀`: the point `(D T, D²)` of the twist.
* `WeierstrassCurve.Manin.xPair`, `WeierstrassCurve.Manin.d`: the reduced pair of `x / D` and
  Manin's height.

## Main results

* `WeierstrassCurve.Manin.d_P₀`: `d P₀ = 1`.
* `WeierstrassCurve.Manin.parallelogram`: `d (P + Q) + d (P - Q) = 2 d P + 2 d Q`.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], §2. The implementation
  notes of `ManinHeight` explain how this development follows it.
-/

section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Manin

variable {k : Type*} [Field k]

/-! ### The twist and the point `P₀` -/

/-- The twist `Y² = X³ + α D X² + β D² X + γ D³` over `k[T]`, where `D = g(T)` for
`g = X³ + α X² + β X + γ`. -/
def twistPoly (α β γ : k) : WeierstrassCurve k[X] :=
  ⟨0, C α * cubicPoly α β γ, 0, C β * cubicPoly α β γ ^ 2, C γ * cubicPoly α β γ ^ 3⟩

/-- The twist over `k(T) = RatFunc k`. -/
def twist (α β γ : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly α β γ).map (algebraMap k[X] (RatFunc k))

variable (α β γ : k)

@[simp] lemma twistPoly_a₁ : (twistPoly α β γ).a₁ = 0 := rfl
@[simp] lemma twistPoly_a₂ : (twistPoly α β γ).a₂ = C α * cubicPoly α β γ := rfl
@[simp] lemma twistPoly_a₃ : (twistPoly α β γ).a₃ = 0 := rfl
@[simp] lemma twistPoly_a₄ : (twistPoly α β γ).a₄ = C β * cubicPoly α β γ ^ 2 := rfl
@[simp] lemma twistPoly_a₆ : (twistPoly α β γ).a₆ = C γ * cubicPoly α β γ ^ 3 := rfl

/-- The discriminant of the twist is `D⁶` times that of `Y² = g(X)`. -/
lemma twistPoly_Δ : (twistPoly α β γ).Δ = cubicPoly α β γ ^ 6 * C (ofCubic α β γ).Δ := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄,
    twistPoly_a₆, ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆, map_add, map_sub,
    map_mul, map_neg, map_pow, map_ofNat, map_zero]
  ring

/-- `(D T, D²)` lies on the twist over `k[T]`. -/
lemma equation_P₀ :
    (twistPoly α β γ).toAffine.Equation (cubicPoly α β γ * X) (cubicPoly α β γ ^ 2) := by
  rw [Affine.equation_iff]
  simp only [twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄, twistPoly_a₆]
  unfold cubicPoly
  ring

variable {α β γ}

lemma twistPoly_Δ_ne_zero (hΔ : (ofCubic α β γ).Δ ≠ 0) : (twistPoly α β γ).Δ ≠ 0 := by
  rw [twistPoly_Δ]
  exact mul_ne_zero (pow_ne_zero _ (cubicPoly_ne_zero α β γ)) (C_ne_zero.2 hΔ)

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)` when `Δ ≠ 0`. -/
lemma nonsingular_of_equation (hΔ : (ofCubic α β γ).Δ ≠ 0) {x y : k[X]}
    (h : (twistPoly α β γ).toAffine.Equation x y) :
    (twist α β γ).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  ((twistPoly α β γ).toAffine.map_nonsingular (RatFunc.algebraMap_injective k) _ _).2
    ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (twistPoly_Δ_ne_zero hΔ)).1 h)

variable (α β γ) in
open scoped Classical in
/-- The point `P₀ = (D T, D²)` of the twist (`0` if these coordinates are singular, which does
not happen when `Δ ≠ 0`, see `P₀_eq`). -/
def P₀ : (twist α β γ).toAffine.Point :=
  if h : (twist α β γ).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) (cubicPoly α β γ * X))
      (algebraMap k[X] (RatFunc k) (cubicPoly α β γ ^ 2)) then .some _ _ h else .zero

lemma P₀_eq (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    P₀ α β γ = .some _ _ (nonsingular_of_equation hΔ (equation_P₀ α β γ)) := by
  rw [P₀, dite_eq_left (nonsingular_of_equation hΔ (equation_P₀ α β γ))]

/-! ### Manin's height -/

/-- The reduced pair `(num, denom)` of `x / D` for an affine point `(x, y)` of the twist, and
`(1, 0)` for the point at infinity. -/
def xPair : (twist α β γ).toAffine.Point → k[X] × k[X]
  | .zero => (1, 0)
  | .some x _ _ => ((x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)).num,
      (x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)).denom)

/-- Manin's height of a point of the twist: `max (deg r) (deg s)` for `x / D = r / s` in lowest
terms, and `0` at infinity. -/
def d (P : (twist α β γ).toAffine.Point) : ℕ := max (xPair P).1.natDegree (xPair P).2.natDegree

lemma xPair_some {x y : RatFunc k} (h : (twist α β γ).toAffine.Nonsingular x y) :
    xPair (.some x y h) = ((x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)).num,
      (x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)).denom) := by
  simp only [xPair]

lemma isCoprime_xPair (P : (twist α β γ).toAffine.Point) :
    IsCoprime (xPair P).1 (xPair P).2 := by
  cases P with
  | zero => exact isCoprime_one_left
  | some x y h => exact RatFunc.isCoprime_num_denom _

lemma algebraMap_cubicPoly_ne_zero (α β γ : k) :
    algebraMap k[X] (RatFunc k) (cubicPoly α β γ) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (cubicPoly_ne_zero α β γ)

/-- The height of an affine point of the twist depends only on `x / D`. -/
lemma d_some_eq_of_div {x y : RatFunc k} (h : (twist α β γ).toAffine.Nonsingular x y)
    {r : RatFunc k} (hx : x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ) = r) :
    d (.some x y h) = max r.num.natDegree r.denom.natDegree := by
  rw [d, xPair_some, hx]

/-- A point with x-coordinate `D f` for a polynomial `f` has height `deg f`. -/
lemma d_some_of_x_eq {x y : RatFunc k} (h : (twist α β γ).toAffine.Nonsingular x y) (f : k[X])
    (hx : x = algebraMap k[X] (RatFunc k) (cubicPoly α β γ * f)) :
    d (.some x y h) = f.natDegree := by
  rw [d, xPair_some, hx, map_mul, mul_div_cancel_left₀ _ (algebraMap_cubicPoly_ne_zero α β γ),
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one]
  exact max_eq_left (Nat.zero_le _)

/-- `d P₀ = 1`. -/
theorem d_P₀ (hΔ : (ofCubic α β γ).Δ ≠ 0) : d (P₀ α β γ) = 1 := by
  rw [P₀_eq hΔ, d_some_of_x_eq _ X rfl, natDegree_X]

/-! ### The parallelogram law -/

/-- The components of `addSubMap` are homogeneous quadratics. -/
private lemma eval₂_smul_addSubMap {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (f : R →+* S) (c : S) (v : Fin 3 → S) (j : Fin 3) :
    MvPolynomial.eval₂ f (c • v) (W.addSubMap j) =
      c ^ 2 * MvPolynomial.eval₂ f v (W.addSubMap j) := by
  fin_cases j <;> simp [addSubMap] <;> ring

variable (α β γ) in
/-- The diagonal `![1, D, D²]` of the conjugation `Λ` between the twist and `Y² = g(X)`. -/
private def twistScale : Fin 3 → RatFunc k :=
  ![1, algebraMap k[X] (RatFunc k) (cubicPoly α β γ),
    algebraMap k[X] (RatFunc k) (cubicPoly α β γ) ^ 2]

variable (α β γ) in
/-- The add-sub map of `Y² = g(X)` at `Λ u` is `Λ` applied to the add-sub map of the twist at
`u`. -/
private lemma eval₂_addSubMap_twistScale (u : Fin 3 → RatFunc k) (j : Fin 3) :
    MvPolynomial.eval₂ ((algebraMap k[X] (RatFunc k)).comp C)
        (fun i ↦ twistScale α β γ i * u i) ((ofCubic α β γ).addSubMap j) =
      twistScale α β γ j * MvPolynomial.eval u ((twist α β γ).addSubMap j) := by
  rw [twist, addSubMap_map, MvPolynomial.eval_map]
  fin_cases j <;> simp [addSubMap, twistScale, b₂, b₄, b₆, b₈, map_ofNat] <;> ring

/-- `(xRep P 0, D · xRep P 1)` is a nonzero multiple of the reduced pair `xPair P`. -/
private lemma exists_xRep_eq (P : (twist α β γ).toAffine.Point) :
    ∃ l : RatFunc k, l ≠ 0 ∧ P.xRep 0 = l * algebraMap k[X] (RatFunc k) (xPair P).1 ∧
      algebraMap k[X] (RatFunc k) (cubicPoly α β γ) * P.xRep 1 =
        l * algebraMap k[X] (RatFunc k) (xPair P).2 := by
  cases P with
  | zero => exact ⟨1, one_ne_zero, by simp [← Affine.Point.zero_def, xPair],
      by simp [← Affine.Point.zero_def, xPair]⟩
  | some x y h =>
    simp only [Affine.Point.xRep_some, xPair_some, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one]
    have hD := algebraMap_cubicPoly_ne_zero α β γ
    set z := x / algebraMap k[X] (RatFunc k) (cubicPoly α β γ)
    have hb : algebraMap k[X] (RatFunc k) z.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (RatFunc.denom_ne_zero _)
    refine ⟨algebraMap k[X] (RatFunc k) (cubicPoly α β γ) / algebraMap k[X] (RatFunc k) z.denom,
      div_ne_zero hD hb, ?_, by field_simp⟩
    rw [show x = algebraMap k[X] (RatFunc k) (cubicPoly α β γ) * z by dsimp [z]; field_simp]
    conv_lhs => rw [← RatFunc.num_div_denom z]
    field_simp

/-- `Λ · sym2x P Q` is a nonzero multiple of the primitive triple
`sym2Pair (xPair P) (xPair Q)`. -/
private lemma exists_twistScale_sym2x (P Q : (twist α β γ).toAffine.Point) :
    ∃ c : RatFunc k, c ≠ 0 ∧ (fun i ↦ twistScale α β γ i * P.sym2x Q i) =
      c • fun i ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair P).1 (xPair P).2 (xPair Q).1 (xPair Q).2 i) := by
  obtain ⟨l, hl, h0, h1⟩ := exists_xRep_eq P
  obtain ⟨l', hl', h0', h1'⟩ := exists_xRep_eq Q
  refine ⟨l * l', mul_ne_zero hl hl', ?_⟩
  funext i
  fin_cases i
  · simp [twistScale, Affine.Point.sym2x_eq, sym2Pair, h0, h0']
    ring
  · simp only [twistScale, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Affine.Point.sym2x_eq, Nat.succ_eq_add_one, Nat.reduceAdd, sym2Pair, Pi.smul_apply, map_add,
      map_mul, smul_eq_mul]
    linear_combination Q.xRep 0 * h1 + P.xRep 0 * h1' +
      l' * algebraMap k[X] (RatFunc k) (xPair Q).2 * h0 +
      l * algebraMap k[X] (RatFunc k) (xPair P).2 * h0'
  · simp only [twistScale, Fin.reduceFinMk, Matrix.cons_val, Affine.Point.sym2x_eq,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, sym2Pair, Pi.smul_apply, map_mul,
      smul_eq_mul]
    linear_combination (algebraMap k[X] (RatFunc k) (cubicPoly α β γ) * Q.xRep 1) * h1 +
      l * algebraMap k[X] (RatFunc k) (xPair P).2 * h1'

open scoped Classical in
/-- Stoll's identity conjugated by `Λ`: the add-sub map of `Y² = g(X)` over `k[T]`, applied to
the triple of `(P, Q)`, is proportional to the triple of `(P + Q, P - Q)`. -/
private lemma exists_smul_eq_addSubMap (P Q : (twist α β γ).toAffine.Point) :
    ∃ s : RatFunc k, s • (fun j ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair (P + Q)).1 (xPair (P + Q)).2 (xPair (P - Q)).1 (xPair (P - Q)).2 j)) =
      fun j ↦ algebraMap k[X] (RatFunc k) (MvPolynomial.eval
        (sym2Pair (xPair P).1 (xPair P).2 (xPair Q).1 (xPair Q).2)
        (((ofCubic α β γ).map C).addSubMap j)) := by
  obtain ⟨t, -, hts⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  obtain ⟨c, hc, hcS⟩ := exists_twistScale_sym2x P Q
  obtain ⟨c', -, hcS'⟩ := exists_twistScale_sym2x (P + Q) (P - Q)
  refine ⟨t * c' / c ^ 2, funext fun j ↦ ?_⟩
  have h2 := congrFun hcS' j
  simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hc), addSubMap_map, MvPolynomial.eval_map,
    MvPolynomial.eval₂_comp_left, mul_comm _ (c ^ 2), ← eval₂_smul_addSubMap, Function.comp_def,
    ← hcS, eval₂_addSubMap_twistScale, ← congrFun hts j, mul_assoc t, ← h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

open scoped Classical in
/-- **Manin's parallelogram law.** On the twist, `d (P + Q) + d (P - Q) = 2 d P + 2 d Q` for all
points `P` and `Q`. -/
theorem parallelogram (hΔ : (ofCubic α β γ).Δ ≠ 0) (P Q : (twist α β γ).toAffine.Point) :
    d (P + Q) + d (P - Q) = 2 * d P + 2 * d Q := by
  obtain ⟨s, hs⟩ := exists_smul_eq_addSubMap P Q
  have hw := isPrim_sym2Pair (isCoprime_xPair P) (isCoprime_xPair Q)
  have h := hgt_eq_of_smul_eq
    (isPrim_sym2Pair (isCoprime_xPair (P + Q)) (isCoprime_xPair (P - Q)))
    (isPrim_addSubMap (ofCubic α β γ) hΔ hw) hs
  rw [hgt_addSubMap _ hΔ hw, hgt_sym2Pair (isCoprime_xPair _) (isCoprime_xPair _),
    hgt_sym2Pair (isCoprime_xPair _) (isCoprime_xPair _)] at h
  simp only [d]
  omega

end WeierstrassCurve.Manin

end
end

-- ===== Hasse.lean =====

/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

/-!
# Hasse's bound via Manin's proof

Let `F` be a finite field of odd characteristic with `q` elements, let
`g = X³ + α X² + β X + γ` over `F` with `Δ ≠ 0`, and let `S = ∑ₓ χ(g(x))`
(`WeierstrassCurve.cubicCharSum`). On the twist of `Y² = g(X)` over `F(T)`
(`WeierstrassCurve.Manin.twist`), the Frobenius point `P₁ = (D T^q, D^((q+3)/2))` has height `q`
and `P₁ - P₀` has height `q + 1 + S`, where `D = g(T)`. The parallelogram law and `d P₀ = 1` then
force `d (P₁ - n • P₀) = n² + S n + q` for every integer `n`. Heights are nonnegative and `q` is
odd, so `S² ≤ 4 q`. Together with the point count `#E(F) = q + 1 + S`
(`WeierstrassCurve.natCard_point_eq`) this is Hasse's bound. The argument is Manin's elementary
proof [Manin1956]; the implementation notes of `ManinHeight` map its steps to this development.

The height of `P₁ - P₀` comes from the group law: `x(P₁ - P₀) / D = N / (T^q - T)²` with
`N = D (D^m + 1)² - (α + T^q + T) (T^q - T)²` and `m = q / 2`. Since `T^q - T = ∏_c (T - c)`,
the reduced denominator is `∏_c (T - c)^(1 + χ(g(c)))`; the exponent of each factor is read off
from Euler's criterion `g(c)^m = χ(g(c))` and from the simple roots of `g`.

## Main definitions

* `WeierstrassCurve.Manin.P₁`: the Frobenius point of the twist.

## Main results

* `WeierstrassCurve.Manin.d_P₁_sub_P₀`: `d (P₁ - P₀) = q + 1 + S`.
* `WeierstrassCurve.Manin.d_P₁_sub_zsmul_P₀`: `d (P₁ - n • P₀) = n² + S n + q`.
* `WeierstrassCurve.cubicCharSum_sq_le`: `S² ≤ 4 q`.
* `WeierstrassCurve.hasse_bound`: `(#E(F) - (q + 1))² ≤ 4 q` for every elliptic curve over a
  finite field of odd characteristic.
* `WeierstrassCurve.abs_natCard_point_sub_le`: `|#E(F) - (q + 1)| ≤ 2 √q`.
* `WeierstrassCurve.hasse_bound_zmod`: `p + 1 - 2 √p ≤ #E(ZMod p) ≤ p + 1 + 2 √p` for every
  prime `p`.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956], §2 (pp. 675–676) and
  Lemma 2 (p. 676).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Theorem 9.72
  (p. 351), which states the bound over `ZMod p` without proof.
-/

section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Manin

/-! ### Two facts about integer sequences -/

/-- Two functions `ℤ → ℤ` that satisfy `f (m + 1) + f (m - 1) = 2 f m + 2` and agree at `0` and
`1` agree everywhere. -/
private lemma eq_of_rec {f g : ℤ → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ m, f (m + 1) + f (m - 1) = 2 * f m + 2)
    (hg : ∀ m, g (m + 1) + g (m - 1) = 2 * g m + 2) (n : ℤ) : f n = g n := by
  suffices h : f n = g n ∧ f (n + 1) = g (n + 1) from h.1
  induction n using Int.induction_on with
  | zero => exact ⟨h0, by rwa [zero_add]⟩
  | succ i ih =>
    have a := hf ((i : ℤ) + 1)
    have b := hg ((i : ℤ) + 1)
    rw [add_sub_cancel_right] at a b
    exact ⟨ih.2, by omega⟩
  | pred i ih =>
    rw [sub_add_cancel]
    exact ⟨by linarith [hf (-(i : ℤ)), hg (-(i : ℤ)), ih.1], ih.1⟩

/-- An integer quadratic `n² + S n + q` with `q` odd that is nonnegative on `ℤ` has `S² ≤ 4 q`.
For `S = 2 k` evaluate at `-k`; for `S = 2 k + 1` evaluate at `-(k + 1)`, which gives
`k (k + 1) ≤ q`, and `k (k + 1)` is even while `q` is odd. -/
private lemma sq_le_of_forall_nonneg {q S : ℤ} (hq : Odd q)
    (h : ∀ n : ℤ, 0 ≤ n ^ 2 + S * n + q) : S ^ 2 ≤ 4 * q := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' S
  · nlinarith [h (-k)]
  · have hlt : k * (k + 1) < q := lt_of_le_of_ne (by nlinarith [h (-(k + 1))]) fun he ↦
      Int.not_even_iff_odd.2 hq (he ▸ Int.even_mul_succ_self k)
    nlinarith

/-! ### Simple roots of the cubic and reduced fractions -/

section SimpleRoots

variable {k : Type*} [Field k] {α β γ : k}

/-- If `Δ ≠ 0`, the roots of `g` are simple: `g'(c) ≠ 0` at every root `c`. This is the
nonsingularity of `Y² = g(X)` at `(c, 0)`. -/
lemma derivative_cubicPoly_eval_ne_zero (hΔ : (ofCubic α β γ).Δ ≠ 0) {c : k}
    (hc : (cubicPoly α β γ).IsRoot c) : (derivative (cubicPoly α β γ)).eval c ≠ 0 := by
  have heq : (ofCubic α β γ).toAffine.Equation c 0 := by
    rw [Affine.equation_iff]
    simp only [ofCubic_a₁, ofCubic_a₂, ofCubic_a₃, ofCubic_a₄, ofCubic_a₆]
    linear_combination -1 * ((eval_cubicPoly α β γ c).symm.trans hc.eq_zero)
  have hns := (Affine.nonsingular_iff _ _).1
    ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 heq)
  have hd : (derivative (cubicPoly α β γ)).eval c = 3 * c ^ 2 + 2 * α * c + β := by
    simp [cubicPoly]; ring
  simpa [hd, eq_comm] using hns.2

/-- If `Δ ≠ 0`, every root of `g` has multiplicity at most one. -/
lemma rootMultiplicity_cubicPoly_le_one (hΔ : (ofCubic α β γ).Δ ≠ 0) (c : k) :
    (cubicPoly α β γ).rootMultiplicity c ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (cubicPoly_ne_zero α β γ)] at h
  exact derivative_cubicPoly_eval_ne_zero hΔ h.1 h.2

/-- If `x = M / H` with `M` and `H` nonzero and coprime, then the reduced numerator and
denominator of `x` have the degrees of `M` and `H`. -/
private lemma natDegree_num_denom_of_eq_div {x : RatFunc k} {M H : k[X]} (hM : M ≠ 0)
    (hH : H ≠ 0) (hMH : IsCoprime M H)
    (hx : x = algebraMap k[X] (RatFunc k) M / algebraMap k[X] (RatFunc k) H) :
    x.num.natDegree = M.natDegree ∧ x.denom.natDegree = H.natDegree := by
  have e : x.num * H = M * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hH).2 hx
  have h1 : x.denom ∣ H :=
    (RatFunc.isCoprime_num_denom x).symm.dvd_of_dvd_mul_left ⟨M, by rw [e, mul_comm]⟩
  have h2 : H ∣ x.denom := hMH.symm.dvd_of_dvd_mul_left ⟨x.num, by rw [← e, mul_comm]⟩
  have hdeg : x.denom.natDegree = H.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h1 h2))
  refine ⟨?_, hdeg⟩
  have hx0 : x ≠ 0 := hx ▸ div_ne_zero ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hM)
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 hH)
  have := congrArg natDegree e
  rw [natDegree_mul (RatFunc.num_ne_zero hx0) hH, natDegree_mul hM (RatFunc.denom_ne_zero x),
    hdeg] at this
  omega

end SimpleRoots

/-! ### The Frobenius point `P₁` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F]

/-- `D^q = g(T^q)` over `F`, where `q = |F|`. -/
private lemma cubicPoly_pow_card (α β γ : F) :
    cubicPoly α β γ ^ Fintype.card F = (X ^ Fintype.card F) ^ 3 +
      C α * (X ^ Fintype.card F) ^ 2 + C β * X ^ Fintype.card F + C γ := by
  rw [← FiniteField.Polynomial.expand_card]
  simp [cubicPoly]

/-- `P₁ = (D T^q, D^((q+3)/2))` lies on the twist over `F[T]`, since `D^q = g(T^q)`. -/
lemma equation_P₁ (hF : ringChar F ≠ 2) (α β γ : F) :
    (twistPoly α β γ).toAffine.Equation (cubicPoly α β γ * X ^ Fintype.card F)
      (cubicPoly α β γ ^ ((Fintype.card F + 3) / 2)) := by
  have hodd : (Fintype.card F + 3) / 2 * 2 = Fintype.card F + 3 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  simp only [Affine.equation_iff, twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, twistPoly_a₄,
    twistPoly_a₆, ← pow_mul, hodd]
  linear_combination cubicPoly α β γ ^ 3 * cubicPoly_pow_card α β γ

variable {α β γ : F}

variable (α β γ) in
open scoped Classical in
/-- The Frobenius point `P₁ = (D T^q, D^((q+3)/2))` of the twist (`0` if these coordinates are
singular, which does not happen in odd characteristic when `Δ ≠ 0`, see `P₁_eq`). -/
def P₁ : (twist α β γ).toAffine.Point :=
  if h : (twist α β γ).toAffine.Nonsingular
      (algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X ^ Fintype.card F))
      (algebraMap F[X] (RatFunc F) (cubicPoly α β γ ^ ((Fintype.card F + 3) / 2))) then
    .some _ _ h
  else .zero

lemma P₁_eq (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    P₁ α β γ = .some _ _ (nonsingular_of_equation hΔ (equation_P₁ hF α β γ)) := by
  rw [P₁, dite_eq_left (nonsingular_of_equation hΔ (equation_P₁ hF α β γ))]

/-- `d P₁ = q`. -/
theorem d_P₁ (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    d (P₁ α β γ) = Fintype.card F := by
  rw [P₁_eq hF hΔ, d_some_of_x_eq _ (X ^ Fintype.card F) rfl, natDegree_X_pow]

/-! ### The height of `P₁ - P₀` -/

/-- `X ^ q - X = ∏ c, (X - C c)` over `F`. -/
private lemma X_pow_card_sub_X_eq_prod :
    (X ^ Fintype.card F - X : F[X]) = ∏ c : F, (X - C c) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hroots := FiniteField.roots_X_pow_card_sub_X F
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub (R := F) <| by
      rw [degree_X]
      exact_mod_cast h1)
    (by rw [hroots, natDegree_X_pow_sub_X h1, Finset.card_val, Finset.card_univ])
  rw [← hprod, hroots]
  rfl

/-- Every `X - C c` divides `X ^ q - X`. -/
private lemma X_sub_C_dvd_X_pow_card_sub_X (c : F) :
    X - C c ∣ (X ^ Fintype.card F - X : F[X]) := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]

variable (α β γ) in
/-- The numerator `N = D (D^m + 1)² - (α + T^q + T) (T^q - T)²` of `x(P₁ - P₀) / D`, where
`m = q / 2`. -/
private def d1Num : F[X] :=
  cubicPoly α β γ * (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) ^ 2 -
    (C α + X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

variable (α β γ) in
/-- `N = T^(2q+1) + (terms of degree at most 2q)`, using `D^q = g(T^q)`. -/
private lemma d1Num_eq (hF : ringChar F ≠ 2) :
    d1Num α β γ = X ^ (2 * Fintype.card F + 1) + (C β * X ^ Fintype.card F + C γ +
      2 * cubicPoly α β γ ^ (Fintype.card F / 2 + 1) + cubicPoly α β γ +
      X ^ (Fintype.card F + 2) + 2 * C α * X ^ (Fintype.card F + 1) - C α * X ^ 2 - X ^ 3) := by
  have hodd : 2 * (Fintype.card F / 2) + 1 = Fintype.card F := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  unfold d1Num
  linear_combination (congrArg (cubicPoly α β γ ^ ·) hodd).trans (cubicPoly_pow_card α β γ)

variable (α β γ) in
/-- `deg N = 2 q + 1`. -/
private lemma natDegree_d1Num (hF : ringChar F ≠ 2) :
    (d1Num α β γ).natDegree = 2 * Fintype.card F + 1 := by
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have h3 : 3 ≤ Fintype.card F := by have := Fintype.one_lt_card (α := F); omega
  rw [d1Num_eq α β γ hF, natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
  have hD : (cubicPoly α β γ ^ (Fintype.card F / 2 + 1)).natDegree ≤
      3 * (Fintype.card F / 2 + 1) := natDegree_pow_le.trans (by rw [natDegree_cubicPoly, mul_comm])
  have hc := natDegree_cubicPoly α β γ
  have hsub {f g : F[X]} {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
      (f - g).natDegree ≤ n := by
    simpa only [max_self] using natDegree_sub_le_of_le hf hg
  refine lt_of_le_of_lt (b := 2 * Fintype.card F) ?_ (by omega)
  repeat' first
    | with_reducible apply hsub
    | with_reducible apply natDegree_add_le_of_degree_le
  all_goals first
    | omega
    | compute_degree
      omega
    | exact natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)

/-- If `g(c) = 0`, then `(T - c)²` does not divide `D (D^m + 1)²`: `c` is a simple root of `D`
and `(D^m + 1)(c) = 1`. -/
private lemma not_sq_dvd_of_eval_eq_zero (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0)
    {c : F} (h0 : (cubicPoly α β γ).eval c = 0) :
    ¬ (X - C c) ^ 2 ∣ cubicPoly α β γ * (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) ^ 2 := by
  intro hDm
  have hm : 0 < Fintype.card F / 2 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    have := Fintype.one_lt_card (α := F)
    omega
  have hcop : IsCoprime (X - C c) (cubicPoly α β γ ^ (Fintype.card F / 2) + 1) :=
    (irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun h ↦ by
      simp only [dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, h0, zero_pow hm.ne', eval_one,
        zero_add, one_ne_zero] at h
  have := rootMultiplicity_cubicPoly_le_one hΔ c
  rw [← not_lt, ← Nat.succ_le_iff, le_rootMultiplicity_iff (cubicPoly_ne_zero α β γ)] at this
  exact this ((hcop.pow (m := 2) (n := 2)).dvd_of_dvd_mul_right hDm)

open scoped Classical in
/-- The group law on the twist: `x(P₁ - P₀) / D = N / (T^q - T)²`, so `d (P₁ - P₀)` is the
height of `N / (T^q - T)²`. -/
private lemma d_P₁_sub_P₀_eq (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    d (P₁ α β γ - P₀ α β γ) = max
      (algebraMap F[X] (RatFunc F) (d1Num α β γ) /
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)).num.natDegree
      (algebraMap F[X] (RatFunc F) (d1Num α β γ) /
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)).denom.natDegree := by
  have hodd : (Fintype.card F + 3) / 2 = Fintype.card F / 2 + 2 := by
    have := FiniteField.odd_card_of_char_ne_two hF
    omega
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hDι := algebraMap_cubicPoly_ne_zero α β γ
  have hx : algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X ^ Fintype.card F) ≠
      algebraMap F[X] (RatFunc F) (cubicPoly α β γ * X) := fun h =>
    hQ (sub_eq_zero.2 (mul_left_cancel₀ (cubicPoly_ne_zero α β γ)
      (RatFunc.algebraMap_injective _ h)))
  rw [P₁_eq hF hΔ, P₀_eq hΔ, sub_eq_add_neg, Affine.Point.neg_some,
    Affine.Point.add_of_X_ne hx]
  refine d_some_eq_of_div _ ?_
  rw [Affine.slope_of_X_ne hx]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃,
    twistPoly_a₁, twistPoly_a₂, twistPoly_a₃, map_zero, zero_mul, sub_zero, add_zero,
    d1Num, hodd, map_mul, map_pow, map_sub, map_add, map_one] at hQι ⊢
  field_simp; ring

variable [DecidableEq F]

variable (α β γ) in
/-- The exponent `1 + χ(g(c)) ∈ {0, 1, 2}` of `T - c` in the reduced denominator of
`N / (T^q - T)²`. -/
private def d1Exp (c : F) : ℕ := (1 + quadraticChar F ((cubicPoly α β γ).eval c)).toNat

variable (α β γ) in
/-- The reduced denominator `H = ∏_c (T - c)^(1 + χ(g(c)))` of `N / (T^q - T)²`. -/
private def d1Den : F[X] := ∏ c, (X - C c) ^ d1Exp α β γ c

variable (α β γ) in
/-- The common factor `G = ∏_c (T - c)^(1 - χ(g(c)))` of `N` and `(T^q - T)²`. -/
private def d1Gcd : F[X] := ∏ c, (X - C c) ^ (2 - d1Exp α β γ c)

private lemma d1Exp_le_two (c : F) : d1Exp α β γ c ≤ 2 := by
  rw [d1Exp]
  rcases quadraticChar_isQuadratic F ((cubicPoly α β γ).eval c) with h | h | h <;> rw [h] <;>
    decide

private lemma d1Gcd_mul_d1Den : d1Gcd α β γ * d1Den α β γ = (X ^ Fintype.card F - X) ^ 2 := by
  rw [X_pow_card_sub_X_eq_prod, ← Finset.prod_pow, d1Gcd, d1Den, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ ↦ by rw [← pow_add, Nat.sub_add_cancel (d1Exp_le_two c)]

private lemma d1Gcd_ne_zero : d1Gcd α β γ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ ↦ pow_ne_zero _ (X_sub_C_ne_zero c)

private lemma d1Den_ne_zero : d1Den α β γ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ ↦ pow_ne_zero _ (X_sub_C_ne_zero c)

private lemma natDegree_d1Den : (d1Den α β γ).natDegree = ∑ c, d1Exp α β γ c := by
  rw [d1Den, natDegree_prod_of_monic _ _ fun c _ ↦ (monic_X_sub_C c).pow _]
  simp

/-- `∑_c (1 + χ(g(c))) = q + S`. -/
private lemma sum_d1Exp :
    (∑ c, (d1Exp α β γ c : ℤ)) = Fintype.card F + cubicCharSum α β γ := by
  have h (c : F) : (d1Exp α β γ c : ℤ) = 1 + quadraticChar F ((cubicPoly α β γ).eval c) :=
    Int.toNat_of_nonneg <| by
      rcases quadraticChar_isQuadratic F ((cubicPoly α β γ).eval c) with h | h | h <;> rw [h] <;>
        decide
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, cubicCharSum]

/-- The three cases for `c ∈ F`: `g(c) = 0`; `g(c)` is a nonzero square; `g(c)` is not a square.
Euler's criterion gives `g(c)^(q/2) = χ(g(c))`. -/
private lemma d1Exp_cases (hF : ringChar F ≠ 2) (c : F) :
    ((cubicPoly α β γ).eval c = 0 ∧ d1Exp α β γ c = 1) ∨
    ((cubicPoly α β γ).eval c ≠ 0 ∧ (cubicPoly α β γ).eval c ^ (Fintype.card F / 2) = 1 ∧
      d1Exp α β γ c = 2) ∨
    ((cubicPoly α β γ).eval c ^ (Fintype.card F / 2) = -1 ∧ d1Exp α β γ c = 0) := by
  have hpow := quadraticChar_eq_pow_of_char_ne_two' hF ((cubicPoly α β γ).eval c)
  by_cases ha : (cubicPoly α β γ).eval c = 0
  · exact Or.inl ⟨ha, by rw [d1Exp, ha, quadraticChar_zero]; rfl⟩
  rcases quadraticChar_dichotomy ha with h | h
  · exact Or.inr (Or.inl ⟨ha, by simp [← hpow, h], congrArg (fun x => (1 + x).toNat) h⟩)
  · exact Or.inr (Or.inr ⟨by simp [← hpow, h], congrArg (fun x => (1 + x).toNat) h⟩)

/-- `G` divides `N`: `T - c` divides both summands of `N` when `g(c) = 0`, and `(T - c)²` does
when `χ(g(c)) = -1`. -/
private lemma d1Gcd_dvd_d1Num (hF : ringChar F ≠ 2) : d1Gcd α β γ ∣ d1Num α β γ := by
  refine Finset.prod_dvd_of_coprime
    (fun a _ b _ hab ↦ (pairwise_coprime_X_sub_C (K := F) (s := id) Function.injective_id hab).pow)
    fun c _ ↦ ?_
  have hQ := X_sub_C_dvd_X_pow_card_sub_X c
  rcases d1Exp_cases (α := α) (β := β) (γ := γ) hF c with ⟨h0, he⟩ | ⟨_, _, he⟩ | ⟨hm, he⟩
  · simp only [he, Nat.reduceSub, pow_one]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_iff_isRoot.2 h0) _)
      (dvd_mul_of_dvd_right (dvd_pow hQ two_ne_zero) _)
  · simp only [he, Nat.sub_self, pow_zero, one_dvd]
  · rw [he]
    have hD : X - C c ∣ cubicPoly α β γ ^ (Fintype.card F / 2) + 1 := by
      simp only [dvd_iff_isRoot, IsRoot.def, eval_add, eval_pow, hm, eval_one, neg_add_cancel]
    exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hD 2) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _)

/-- If `N = G M`, then `M` and `H` are coprime: no `T - c` with `1 + χ(g(c)) > 0` divides `M`.
For `χ(g(c)) = 1` this is `N(c) = 4 g(c) ≠ 0`; for `g(c) = 0` it is
`not_sq_dvd_of_eval_eq_zero`. -/
private lemma isCoprime_d1Den (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) {M : F[X]}
    (hM : d1Num α β γ = d1Gcd α β γ * M) : IsCoprime M (d1Den α β γ) := by
  refine IsCoprime.prod_right fun c _ ↦ ?_
  have hQ := X_sub_C_dvd_X_pow_card_sub_X c
  rcases Nat.eq_zero_or_pos (d1Exp α β γ c) with h0e | hpos
  · simp only [h0e, pow_zero, isCoprime_one_right]
  refine IsCoprime.pow_right ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hdvd ↦ ?_).symm
  have hN : X - C c ∣ d1Num α β γ := hM ▸ dvd_mul_of_dvd_right hdvd _
  rcases d1Exp_cases (α := α) (β := β) (γ := γ) hF c with ⟨h0, he⟩ | ⟨h0, h1, _⟩ | ⟨_, he⟩
  · have hG : X - C c ∣ d1Gcd α β γ := by
      have h1 : (X - C c) ^ (2 - d1Exp α β γ c) = X - C c := by
        simp only [he, Nat.reduceSub, pow_one]
      exact h1 ▸ Finset.dvd_prod_of_mem
        (fun c ↦ (X - C c) ^ (2 - d1Exp α β γ c)) (Finset.mem_univ c)
    have hN2 : (X - C c) ^ 2 ∣ d1Num α β γ := hM ▸ pow_two (X - C c) ▸ mul_dvd_mul hG hdvd
    refine not_sq_dvd_of_eval_eq_zero hF hΔ h0 ?_
    have hd := dvd_add hN2
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) (C α + X ^ Fintype.card F + X))
    rwa [d1Num, sub_add_cancel] at hd
  · rw [dvd_iff_isRoot, IsRoot.def, d1Num] at hN
    simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_one, eval_X, eval_C,
      FiniteField.pow_card, sub_self, h1] at hN
    exact mul_ne_zero h0 (pow_ne_zero 2 (Ring.two_ne_zero hF)) (by rw [← hN]; ring)
  · omega

open scoped Classical in
/-- Manin's value `d (P₁ - P₀) = q + 1 + S`, where `S = ∑ₓ χ(g(x))`. -/
theorem d_P₁_sub_P₀ (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    (d (P₁ α β γ - P₀ α β γ) : ℤ) = Fintype.card F + 1 + cubicCharSum α β γ := by
  obtain ⟨M, hM⟩ := d1Gcd_dvd_d1Num (α := α) (β := β) (γ := γ) hF
  have hN0 : d1Num α β γ ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_d1Num α β γ hF]; omega)
  have hM0 : M ≠ 0 := fun h ↦ hN0 (by rwa [h, mul_zero] at hM)
  have hGι : algebraMap F[X] (RatFunc F) (d1Gcd α β γ) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 d1Gcd_ne_zero
  have hx : algebraMap F[X] (RatFunc F) (d1Num α β γ) /
      algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2) =
      algebraMap F[X] (RatFunc F) M / algebraMap F[X] (RatFunc F) (d1Den α β γ) := by
    rw [hM, ← d1Gcd_mul_d1Den, map_mul, map_mul, mul_div_mul_left _ _ hGι]
  obtain ⟨h1, h2⟩ := natDegree_num_denom_of_eq_div hM0 d1Den_ne_zero
    (isCoprime_d1Den hF hΔ hM) hx
  rw [d_P₁_sub_P₀_eq hF hΔ, h1, h2]
  have hdegN := natDegree_d1Num α β γ hF
  rw [hM, natDegree_mul d1Gcd_ne_zero hM0] at hdegN
  have hdegQ := congrArg natDegree (d1Gcd_mul_d1Den (α := α) (β := β) (γ := γ))
  rw [natDegree_mul d1Gcd_ne_zero d1Den_ne_zero, natDegree_pow,
    natDegree_X_pow_sub_X Fintype.one_lt_card] at hdegQ
  have hMdeg : M.natDegree = (d1Den α β γ).natDegree + 1 := by omega
  rw [max_eq_left (by omega), hMdeg, natDegree_d1Den, Nat.cast_add, Nat.cast_sum, sum_d1Exp,
    Nat.cast_one]
  ring

open scoped Classical in
/-- Manin's closed form: `d (P₁ - n • P₀) = n² + S n + q` for every `n : ℤ`. This is a two-sided
induction from the parallelogram law with `P = P₁ - n • P₀` and `Q = P₀`, starting from
`d P₁ = q` and `d (P₁ - P₀) = q + 1 + S`. -/
theorem d_P₁_sub_zsmul_P₀ (hF : ringChar F ≠ 2) (hΔ : (ofCubic α β γ).Δ ≠ 0) (n : ℤ) :
    (d (P₁ α β γ - n • P₀ α β γ) : ℤ) = n ^ 2 + cubicCharSum α β γ * n + Fintype.card F := by
  refine eq_of_rec (f := fun n ↦ (d (P₁ α β γ - n • P₀ α β γ) : ℤ))
    (g := fun n ↦ n ^ 2 + cubicCharSum α β γ * n + Fintype.card F)
    (by simp only [zero_zsmul, sub_zero, d_P₁ hF hΔ]; ring)
    (by simp only [one_zsmul, d_P₁_sub_P₀ hF hΔ]; ring)
    (fun m ↦ ?_) (fun _ ↦ by ring) n
  have h := parallelogram hΔ (P₁ α β γ - m • P₀ α β γ) (P₀ α β γ)
  have e1 : P₁ α β γ - m • P₀ α β γ + P₀ α β γ = P₁ α β γ - (m - 1) • P₀ α β γ := by
    rw [sub_zsmul, one_zsmul]; abel
  have e2 : P₁ α β γ - m • P₀ α β γ - P₀ α β γ = P₁ α β γ - (m + 1) • P₀ α β γ := by
    rw [add_zsmul, one_zsmul]; abel
  rw [d_P₀ hΔ, e1, e2] at h
  omega

end Frobenius

end WeierstrassCurve.Manin

namespace WeierstrassCurve

/-- **Manin's bound** on the character sum: `S² ≤ 4 q` when `Y² = g(X)` is elliptic over a finite
field of odd characteristic with `q` elements. -/
theorem cubicCharSum_sq_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {α β γ : F} (hΔ : (ofCubic α β γ).Δ ≠ 0) :
    cubicCharSum α β γ ^ 2 ≤ 4 * (Fintype.card F : ℤ) := by
  have hodd : Odd (Fintype.card F : ℤ) :=
    mod_cast Nat.odd_iff.2 (FiniteField.odd_card_of_char_ne_two hF)
  exact Manin.sq_le_of_forall_nonneg hodd fun n ↦
    Manin.d_P₁_sub_zsmul_P₀ hF hΔ n ▸ Nat.cast_nonneg _

/-- **Hasse's bound**: an elliptic curve `E` over a finite field `F` of odd characteristic with
`q` elements has `(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  classical
  rw [natCard_point_eq hF W, add_sub_cancel_left]
  exact cubicCharSum_sq_le hF (Δ_ofCubic W (Ring.two_ne_zero hF) ▸ W.isUnit_Δ.ne_zero)

/-- **Hasse's bound**, real form: `|#E(F) - (q + 1)| ≤ 2 √q`. -/
theorem abs_natCard_point_sub_le {F : Type*} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
    (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)| ≤
      2 * Real.sqrt (Fintype.card F) := by
  have h : ((Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := mod_cast hasse_bound hF W
  calc |(Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)|
      ≤ Real.sqrt (4 * Fintype.card F) := Real.abs_le_sqrt h
    _ = 2 * Real.sqrt (Fintype.card F) := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq (by norm_num)]

end WeierstrassCurve

end
end

-- ===== HasseCharTwo.lean =====

/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

/-!
# Manin's proof of Hasse's bound in characteristic two: supersingular curves

Work in progress. Over a finite field `F` of characteristic two with `q = 2 ^ n` elements, a
curve with `j = 0` has the normal form `Y² + a Y = f(X)` with `f = X³ + b X + c` and `a ≠ 0`.
Its Artin–Schreier twist over `F(T)` is `Y² + a Y = f(X) + f(T)`; it has the same `x`-coordinate
formulas as the original curve, so Manin's height satisfies the parallelogram law with no
rescaling. The Frobenius point is `P₀ = (T^q, h)` with `h = a · tr(f(T) / a²)`, where
`tr u = u + u² + ⋯ + u^(2^(n-1))`, and `Q = (T, 0)`.

## References

* [Ju. I. Manin, *On cubic congruences to a prime modulus*][Manin1956].
* M. Soeten, *Hasse's Theorem on Elliptic Curves*, master's thesis, University of Groningen (2013),
  Chapter 4; published as A. Chahal, A. Soomro, J. Top, *A supplement to Manin's proof of the
  Hasse inequality*, Rocky Mountain J. Math. 44 (2014).
-/

section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Manin.CharTwo

/-! ### The trace polynomial -/

section Trace

variable {R : Type*} [CommRing R]

/-- `trace n u = u + u² + u⁴ + ⋯ + u ^ 2 ^ (n - 1)`. -/
def trace (n : ℕ) (u : R) : R := ∑ i ∈ Finset.range n, u ^ 2 ^ i

variable [CharP R 2]

/-- `tr(u)² + tr(u) = u ^ 2 ^ n + u` in characteristic two. -/
lemma trace_sq_add (n : ℕ) (u : R) : trace n u ^ 2 + trace n u = u ^ 2 ^ n + u := by
  induction n with
  | zero =>
    simp only [trace, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
    linear_combination (-u) * CharTwo.two_eq_zero (R := R)
  | succ n ih =>
    have hv : (u ^ 2 ^ n) ^ 2 = u ^ 2 ^ (n + 1) := by rw [← pow_mul, pow_succ]
    rw [trace, Finset.sum_range_succ, ← trace, CharTwo.add_sq]
    linear_combination ih + hv + (u ^ 2 ^ n) * CharTwo.two_eq_zero (R := R)

end Trace

/-! ### The curve, its twist and the point `Q` -/

section General

variable {k : Type*} [Field k]

/-- The cubic `f = X³ + b X + c`. -/
def cubic (b c : k) : k[X] := X ^ 3 + C b * X + C c

/-- The curve `Y² + a Y = X³ + b X + c`. -/
def ss (a b c : k) : WeierstrassCurve k := ⟨0, 0, a, b, c⟩

/-- The twist `Y² + a Y = X³ + b X + (T³ + b T)` over `k[T]`. -/
def twistPoly (a b : k) : WeierstrassCurve k[X] := ⟨0, 0, C a, C b, X ^ 3 + C b * X⟩

/-- The twist over `k(T) = RatFunc k`. -/
def twist (a b : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly a b).map (algebraMap k[X] (RatFunc k))

variable [CharP k 2]

lemma ss_Δ (a b c : k) : (ss a b c).Δ = a ^ 4 := by
  simp only [Δ, b₂, b₄, b₆, b₈, ss]
  linear_combination (-32 * b ^ 3 - 14 * a ^ 4 - 108 * a ^ 2 * c - 216 * c ^ 2) *
    CharTwo.two_eq_zero (R := k)

lemma twistPoly_Δ (a b : k) : (twistPoly a b).Δ = C a ^ 4 := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistPoly]
  linear_combination (-32 * C b ^ 3 - 14 * C a ^ 4 - 108 * C a ^ 2 * (X ^ 3 + C b * X) -
    216 * (X ^ 3 + C b * X) ^ 2) * CharTwo.two_eq_zero (R := k[X])

variable {a : k}

lemma twistPoly_Δ_ne_zero (ha : a ≠ 0) (b : k) : (twistPoly a b).Δ ≠ 0 := by
  rw [twistPoly_Δ]
  exact pow_ne_zero _ (C_ne_zero.2 ha)

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)`. -/
lemma nonsingular_of_equation (ha : a ≠ 0) {b : k} {x y : k[X]}
    (h : (twistPoly a b).toAffine.Equation x y) :
    (twist a b).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  ((twistPoly a b).toAffine.map_nonsingular (RatFunc.algebraMap_injective k) _ _).2
    ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (twistPoly_Δ_ne_zero ha b)).1 h)

/-- `Q = (T, 0)` lies on the twist. -/
lemma equation_Q (a b : k) : (twistPoly a b).toAffine.Equation X 0 := by
  rw [Affine.equation_iff]
  simp only [twistPoly]
  linear_combination (-(X ^ 3 + C b * X)) * CharTwo.two_eq_zero (R := k[X])

/-- The point `Q = (T, 0)` of the twist. -/
def Q (ha : a ≠ 0) (b : k) : (twist a b).toAffine.Point :=
  .some _ _ (nonsingular_of_equation ha (equation_Q a b))

/-! ### Manin's height and the parallelogram law -/

variable {b : k}

/-- The reduced pair `(num, denom)` of the `x`-coordinate, and `(1, 0)` at infinity. -/
def xPair : (twist a b).toAffine.Point → k[X] × k[X]
  | .zero => (1, 0)
  | .some x _ _ => (x.num, x.denom)

/-- Manin's height: `max (deg r) (deg s)` for `x = r / s` in lowest terms, and `0` at
infinity. -/
def d (P : (twist a b).toAffine.Point) : ℕ := max (xPair P).1.natDegree (xPair P).2.natDegree

lemma d_some {x y : RatFunc k} (h : (twist a b).toAffine.Nonsingular x y) :
    d (.some x y h) = max x.num.natDegree x.denom.natDegree := rfl

/-- A point whose `x`-coordinate is a polynomial `f` has height `deg f`. -/
lemma d_some_of_x_eq {x y : RatFunc k} (h : (twist a b).toAffine.Nonsingular x y) (f : k[X])
    (hx : x = algebraMap k[X] (RatFunc k) f) : d (.some x y h) = f.natDegree := by
  rw [d_some, hx, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one]
  exact max_eq_left (Nat.zero_le _)

lemma d_Q (ha : a ≠ 0) (b : k) : d (Q ha b) = 1 := by
  rw [Q, d_some_of_x_eq _ X rfl, natDegree_X]

lemma isCoprime_xPair (P : (twist a b).toAffine.Point) :
    IsCoprime (xPair P).1 (xPair P).2 := by
  cases P with
  | zero => exact isCoprime_one_left
  | some x y h => exact RatFunc.isCoprime_num_denom x

/-- `xRep P` is a nonzero multiple of the reduced pair `xPair P`. -/
private lemma exists_xRep_eq (P : (twist a b).toAffine.Point) :
    ∃ l : RatFunc k, l ≠ 0 ∧ P.xRep 0 = l * algebraMap k[X] (RatFunc k) (xPair P).1 ∧
      P.xRep 1 = l * algebraMap k[X] (RatFunc k) (xPair P).2 := by
  cases P with
  | zero => exact ⟨1, one_ne_zero, by simp [← Affine.Point.zero_def, xPair],
      by simp [← Affine.Point.zero_def, xPair]⟩
  | some x y h =>
    have hb : algebraMap k[X] (RatFunc k) x.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (RatFunc.denom_ne_zero _)
    refine ⟨(algebraMap k[X] (RatFunc k) x.denom)⁻¹, inv_ne_zero hb, ?_, ?_⟩
    · simp only [Affine.Point.xRep_some, xPair, Matrix.cons_val_zero]
      conv_lhs => rw [← RatFunc.num_div_denom x]
      field_simp
    · simp only [Affine.Point.xRep_some, xPair, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp

/-- `sym2x P P'` is a nonzero multiple of the primitive triple of the reduced pairs. -/
private lemma exists_sym2x (P P' : (twist a b).toAffine.Point) :
    ∃ c : RatFunc k, c ≠ 0 ∧ P.sym2x P' = c • fun i ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair P).1 (xPair P).2 (xPair P').1 (xPair P').2 i) := by
  obtain ⟨l, hl, h0, h1⟩ := exists_xRep_eq P
  obtain ⟨l', hl', h0', h1'⟩ := exists_xRep_eq P'
  refine ⟨l * l', mul_ne_zero hl hl', ?_⟩
  funext i
  fin_cases i <;> simp [Affine.Point.sym2x_eq, sym2Pair, h0, h1, h0', h1'] <;> ring

variable (a b) in
/-- In characteristic two the twist has the `b`-invariants, hence the add-sub map, of the curve
`Y² + a Y = X³ + b X`. -/
private lemma twistPoly_addSubMap (j : Fin 3) :
    (twistPoly a b).addSubMap j = ((ss a b 0).map C).addSubMap j := by
  have h2 : (twistPoly a b).b₂ = ((ss a b 0).map C).b₂ := by
    simp [b₂, twistPoly, ss]
  have h4 : (twistPoly a b).b₄ = ((ss a b 0).map C).b₄ := by
    simp [b₄, twistPoly, ss]
  have h6 : (twistPoly a b).b₆ = ((ss a b 0).map C).b₆ := by
    simp only [b₆, map_a₃, map_a₆, twistPoly, ss, map_zero, mul_zero, add_zero]
    linear_combination 2 * (X ^ 3 + C b * X) * CharTwo.two_eq_zero (R := k[X])
  have h8 : (twistPoly a b).b₈ = ((ss a b 0).map C).b₈ := by
    simp [b₈, map_b₈, twistPoly, ss, map_ofNat]
  unfold addSubMap
  rw [h2, h4, h6, h8]

/-- The components of `addSubMap` are homogeneous quadratics. -/
private lemma eval_smul_addSubMap {R : Type*} [CommRing R] (W : WeierstrassCurve R) (c : R)
    (v : Fin 3 → R) (j : Fin 3) :
    MvPolynomial.eval (c • v) (W.addSubMap j) = c ^ 2 * MvPolynomial.eval v (W.addSubMap j) := by
  fin_cases j <;> simp [addSubMap] <;> ring

variable (a b) in
private lemma eval_algebraMap_addSubMap (w : Fin 3 → k[X]) (j : Fin 3) :
    MvPolynomial.eval (fun i ↦ algebraMap k[X] (RatFunc k) (w i)) ((twist a b).addSubMap j) =
      algebraMap k[X] (RatFunc k) (MvPolynomial.eval w (((ss a b 0).map C).addSubMap j)) := by
  rw [twist, addSubMap_map, twistPoly_addSubMap, MvPolynomial.eval_map]
  exact (MvPolynomial.eval₂_comp_left (algebraMap k[X] (RatFunc k)) (RingHom.id _) w _).symm

open scoped Classical in
/-- Stoll's identity on the twist, read on primitive triples over `k[T]`. -/
private lemma exists_smul_eq_addSubMap (P P' : (twist a b).toAffine.Point) :
    ∃ s : RatFunc k, s • (fun j ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair (P + P')).1 (xPair (P + P')).2 (xPair (P - P')).1
          (xPair (P - P')).2 j)) =
      fun j ↦ algebraMap k[X] (RatFunc k) (MvPolynomial.eval
        (sym2Pair (xPair P).1 (xPair P).2 (xPair P').1 (xPair P').2)
        (((ss a b 0).map C).addSubMap j)) := by
  obtain ⟨t, -, hts⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P P'
  obtain ⟨c, hc, hcS⟩ := exists_sym2x P P'
  obtain ⟨c', -, hcS'⟩ := exists_sym2x (P + P') (P - P')
  refine ⟨t * c' / c ^ 2, funext fun j ↦ ?_⟩
  have h := congrFun hts j
  rw [hcS', hcS, eval_smul_addSubMap, eval_algebraMap_addSubMap] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
  field_simp
  linear_combination h

open scoped Classical in
/-- **Manin's parallelogram law** on the Artin–Schreier twist:
`d (P + P') + d (P - P') = 2 d P + 2 d P'`. -/
theorem parallelogram (ha : a ≠ 0) (P P' : (twist a b).toAffine.Point) :
    d (P + P') + d (P - P') = 2 * d P + 2 * d P' := by
  obtain ⟨s, hs⟩ := exists_smul_eq_addSubMap P P'
  have hΔ : (ss a b 0).Δ ≠ 0 := by rw [ss_Δ]; exact pow_ne_zero _ ha
  have hw := isPrim_sym2Pair (isCoprime_xPair P) (isCoprime_xPair P')
  have h := hgt_eq_of_smul_eq
    (isPrim_sym2Pair (isCoprime_xPair (P + P')) (isCoprime_xPair (P - P')))
    (isPrim_addSubMap (ss a b 0) hΔ hw) hs
  rw [hgt_addSubMap _ hΔ hw, hgt_sym2Pair (isCoprime_xPair _) (isCoprime_xPair _),
    hgt_sym2Pair (isCoprime_xPair _) (isCoprime_xPair _)] at h
  simp only [d]
  omega

end General

/-! ### The Frobenius point `P₀` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {a : F}

/-- `u = f(T) / a²`, whose trace gives the Frobenius point. -/
def frobU (a b c : F) : F[X] := C (a⁻¹ ^ 2) * cubic b c

/-- `h = a · tr(f(T) / a²)`, the `y`-coordinate of the Frobenius point. -/
def frobY (n : ℕ) (a b c : F) : F[X] := C a * trace n (frobU a b c)

/-- `f^q = f(T^q)` over `F`. -/
private lemma cubic_pow_card (b c : F) :
    cubic b c ^ Fintype.card F =
      (X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c := by
  rw [← FiniteField.Polynomial.expand_card]
  simp [cubic]

/-- `u ^ q = (f(T^q)) / a²`. -/
private lemma frobU_pow_card (a b c : F) :
    frobU a b c ^ Fintype.card F =
      C (a⁻¹ ^ 2) * ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c) := by
  rw [frobU, mul_pow, ← C_pow, FiniteField.pow_card, cubic_pow_card]

private lemma C_sq_mul_C_inv_sq (ha : a ≠ 0) : C a ^ 2 * C (a⁻¹ ^ 2) = (1 : F[X]) := by
  rw [← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ ha, one_pow, C_1]

/-- `P₀ = (T^q, h)` lies on the twist over `F[T]`. -/
lemma equation_P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    (twistPoly a b).toAffine.Equation (X ^ Fintype.card F) (frobY n a b c) := by
  have hu := trace_sq_add n (frobU a b c)
  rw [← hq, frobU_pow_card] at hu
  have hinv := C_sq_mul_C_inv_sq ha
  rw [Affine.equation_iff]
  simp only [twistPoly, frobY, frobU, cubic] at hu ⊢
  linear_combination C a ^ 2 * hu +
    ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c + (X ^ 3 + C b * X + C c)) * hinv +
    C c * CharTwo.two_eq_zero (R := F[X])

/-- The Frobenius point `P₀ = (T^q, h)` of the twist. -/
def P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) : (twist a b).toAffine.Point :=
  .some _ _ (nonsingular_of_equation ha (equation_P₀ b c ha hq))

/-- `d P₀ = q`. -/
theorem d_P₀ (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (P₀ b c ha hq) = Fintype.card F := by
  rw [P₀, d_some_of_x_eq _ (X ^ Fintype.card F) rfl, natDegree_X_pow]

/-- The numerator `N = (h + a)² - (T^q + T) (T^q - T)²` of `x(P₀ - Q)`. -/
private def numer (n : ℕ) (a b c : F) : F[X] :=
  (frobY n a b c + C a) ^ 2 - (X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

open scoped Classical in
/-- The group law on the twist: `x(P₀ - Q) = N / (T^q - T)²`. -/
private lemma x_P₀_sub_Q (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (P₀ b c ha hq - Q ha b) = max
      (algebraMap F[X] (RatFunc F) (numer n a b c) /
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)).num.natDegree
      (algebraMap F[X] (RatFunc F) (numer n a b c) /
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)).denom.natDegree := by
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hx : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F) ≠ algebraMap F[X] (RatFunc F) X :=
    fun h ↦ hQ (sub_eq_zero.2 (RatFunc.algebraMap_injective _ h))
  rw [P₀, Q, sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx, d_some]
  rw [Affine.slope_of_X_ne hx]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃, twistPoly, map_zero,
    zero_mul, sub_zero, numer, map_mul, map_pow, map_sub, map_add] at hQι ⊢
  congr 2 <;> field_simp <;> ring

/-! ### The degree of `N` -/

private lemma numer_eq (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    numer n a b c = X ^ (2 * Fintype.card F + 1) + (C b * X ^ Fintype.card F + C c + cubic b c +
      C a ^ 2 * trace n (frobU a b c) + C a ^ 2 + X ^ (Fintype.card F + 2) - X ^ 3) := by
  have hu := trace_sq_add n (frobU a b c)
  rw [← hq, frobU_pow_card] at hu
  have hinv := C_sq_mul_C_inv_sq ha
  simp only [numer, frobY, frobU] at hu ⊢
  linear_combination C a ^ 2 * hu +
    ((X ^ Fintype.card F) ^ 3 + C b * X ^ Fintype.card F + C c + cubic b c) * hinv

private lemma natDegree_cubic_le (b c : F) : (cubic b c).natDegree ≤ 3 := by
  unfold cubic
  compute_degree!

private lemma natDegree_trace_le (hq : Fintype.card F = 2 ^ n) (a b c : F) :
    (trace n (frobU a b c)).natDegree ≤ 2 * Fintype.card F := by
  unfold trace
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ natDegree_pow_le.trans ?_
  have hi : i + 1 ≤ n := Finset.mem_range.1 hi
  have h1 : (frobU a b c).natDegree ≤ 3 :=
    (natDegree_C_mul_le _ _).trans (natDegree_cubic_le b c)
  have h2 : 2 ^ (i + 1) ≤ 2 ^ n := Nat.pow_le_pow_right two_pos hi
  have h3 : 2 ^ (i + 1) = 2 ^ i * 2 := pow_succ 2 i
  rw [hq]
  calc 2 ^ i * (frobU a b c).natDegree ≤ 2 ^ i * 3 := Nat.mul_le_mul_left _ h1
    _ ≤ 2 * 2 ^ n := by omega

/-- `deg N = 2 q + 1`. -/
private lemma natDegree_numer (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    (numer n a b c).natDegree = 2 * Fintype.card F + 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hS := natDegree_trace_le hq a b c
  have hf := natDegree_cubic_le b c
  have hsub {f g : F[X]} {m : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ m) :
      (f - g).natDegree ≤ m := by simpa only [max_self] using natDegree_sub_le_of_le hf hg
  rw [numer_eq b c ha hq, natDegree_add_eq_left_of_natDegree_lt] <;> rw [natDegree_X_pow]
  refine Nat.lt_succ_of_le (hsub (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
    (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_) ?_) ?_) ?_)
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · rw [natDegree_C]; omega
  · omega
  · exact natDegree_mul_le.trans (by rw [← C_pow, natDegree_C]; omega)
  · rw [← C_pow, natDegree_C]; omega
  · rw [natDegree_X_pow]; omega
  · rw [natDegree_X_pow]; omega

/-! ### Values at the points of `F` -/

omit [Fintype F] [CharP F 2] in
private lemma trace_eval (u : F[X]) (x : F) : (trace n u).eval x = trace n (u.eval x) := by
  simp only [trace, eval_finsetSum, eval_pow]

/-- Over `F` the trace takes only the values `0` and `1`. -/
lemma trace_eq_zero_or_one (hq : Fintype.card F = 2 ^ n) (v : F) :
    trace n v = 0 ∨ trace n v = 1 := by
  have h := trace_sq_add n v
  rw [← hq, FiniteField.pow_card] at h
  have h' : trace n v * (trace n v + 1) = 0 := by
    linear_combination h + v * CharTwo.two_eq_zero (R := F)
  rcases mul_eq_zero.1 h' with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linear_combination h1 - CharTwo.two_eq_zero (R := F))

omit [Fintype F] [CharP F 2] in
private lemma eval_frobY (b c x : F) :
    (frobY n a b c).eval x = a * trace n (a⁻¹ ^ 2 * (cubic b c).eval x) := by
  simp only [frobY, frobU, eval_mul, eval_C, trace_eval]

private lemma eval_numer (b c x : F) :
    (numer n a b c).eval x = ((frobY n a b c).eval x + a) ^ 2 := by
  simp only [numer, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C,
    FiniteField.pow_card, sub_self]
  ring

/-- `X ^ q - X = ∏ c, (X - C c)` over `F`. -/
lemma X_pow_card_sub_X_eq_prod :
    (X ^ Fintype.card F - X : F[X]) = ∏ c : F, (X - C c) := by
  have h1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hroots := FiniteField.roots_X_pow_card_sub_X F
  have hprod := prod_multiset_X_sub_C_of_monic_of_roots_card_eq
    (monic_X_pow_sub (R := F) <| by
      rw [degree_X]
      exact_mod_cast h1)
    (by rw [hroots, natDegree_X_pow_sub_X h1, Finset.card_val, Finset.card_univ])
  rw [← hprod, hroots]
  rfl

lemma X_sub_C_dvd_X_pow_card_sub_X (c : F) :
    X - C c ∣ (X ^ Fintype.card F - X : F[X]) := by
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, FiniteField.pow_card, sub_self]

/-- If `x = M / H` with `M`, `H` nonzero and coprime, the reduced numerator and denominator of `x`
have the degrees of `M` and `H`. -/
lemma natDegree_num_denom_of_eq_div {x : RatFunc F} {M H : F[X]} (hM : M ≠ 0)
    (hH : H ≠ 0) (hMH : IsCoprime M H)
    (hx : x = algebraMap F[X] (RatFunc F) M / algebraMap F[X] (RatFunc F) H) :
    x.num.natDegree = M.natDegree ∧ x.denom.natDegree = H.natDegree := by
  have e : x.num * H = M * x.denom := (RatFunc.num_mul_eq_mul_denom_iff hH).2 hx
  have h1 : x.denom ∣ H :=
    (RatFunc.isCoprime_num_denom x).symm.dvd_of_dvd_mul_left ⟨M, by rw [e, mul_comm]⟩
  have h2 : H ∣ x.denom := hMH.symm.dvd_of_dvd_mul_left ⟨x.num, by rw [← e, mul_comm]⟩
  have hdeg : x.denom.natDegree = H.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (associated_of_dvd_dvd h1 h2))
  refine ⟨?_, hdeg⟩
  have hx0 : x ≠ 0 := hx ▸ div_ne_zero ((map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hM)
    ((map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).2 hH)
  have := congrArg natDegree e
  rw [natDegree_mul (RatFunc.num_ne_zero hx0) hH, natDegree_mul hM (RatFunc.denom_ne_zero x),
    hdeg] at this
  omega

/-! ### The height of `P₀ - Q` -/

variable [DecidableEq F]

/-- The trace value `tr(f(x) / a²) ∈ {0, 1}` at `x ∈ F`. -/
private def trAt (n : ℕ) (a b c x : F) : F := trace n (a⁻¹ ^ 2 * (cubic b c).eval x)

/-- The exponent `2` or `0` of `T - x` in the reduced denominator of `N / (T^q - T)²`. -/
private def expo (n : ℕ) (a b c x : F) : ℕ := if trAt n a b c x = 0 then 2 else 0

/-- The reduced denominator `∏_x (T - x) ^ expo x`. -/
private def den (n : ℕ) (a b c : F) : F[X] := ∏ x, (X - C x) ^ expo n a b c x

/-- The common factor `∏_x (T - x) ^ (2 - expo x)` of `N` and `(T^q - T)²`. -/
private def gcdP (n : ℕ) (a b c : F) : F[X] := ∏ x, (X - C x) ^ (2 - expo n a b c x)

private lemma expo_le_two (b c x : F) : expo n a b c x ≤ 2 := by
  unfold expo; split_ifs <;> omega

private lemma gcdP_mul_den (b c : F) :
    gcdP n a b c * den n a b c = (X ^ Fintype.card F - X) ^ 2 := by
  rw [X_pow_card_sub_X_eq_prod, ← Finset.prod_pow, gcdP, den, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ by rw [← pow_add, Nat.sub_add_cancel (expo_le_two b c x)]

private lemma gcdP_ne_zero (b c : F) : gcdP n a b c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun x _ ↦ pow_ne_zero _ (X_sub_C_ne_zero x)

private lemma den_ne_zero (b c : F) : den n a b c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun x _ ↦ pow_ne_zero _ (X_sub_C_ne_zero x)

private lemma natDegree_den (b c : F) :
    (den n a b c).natDegree = 2 * Nat.card {x : F // trAt n a b c x = 0} := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, den,
    natDegree_prod_of_monic _ _ fun x _ ↦ (monic_X_sub_C x).pow _]
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, expo]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `G` divides `N`: where `tr = 1`, `T - x` divides `h + a`, so `(T - x)²` divides `N`. -/
private lemma gcdP_dvd_numer (b c : F) (hq : Fintype.card F = 2 ^ n) :
    gcdP n a b c ∣ numer n a b c := by
  refine Finset.prod_dvd_of_coprime
    (fun x _ y _ hxy ↦ (pairwise_coprime_X_sub_C (K := F) (s := id) Function.injective_id hxy).pow)
    fun x _ ↦ ?_
  rcases trace_eq_zero_or_one hq (a⁻¹ ^ 2 * (cubic b c).eval x) with h0 | h1
  · simp only [expo, trAt, h0, if_true, Nat.sub_self, pow_zero, one_dvd]
  · have hne : trAt n a b c x ≠ 0 := by rw [trAt, h1]; exact one_ne_zero
    simp only [expo, hne, if_false, Nat.sub_zero]
    have hY : X - C x ∣ frobY n a b c + C a := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_C, eval_frobY, h1, mul_one,
        CharTwo.add_self_eq_zero]
    exact dvd_sub (pow_dvd_pow_of_dvd hY 2)
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_sub_C_dvd_X_pow_card_sub_X x) 2) _)

/-- If `N = G M`, then `M` and the reduced denominator are coprime: where `tr = 0`,
`N(x) = a² ≠ 0`. -/
private lemma isCoprime_den (b c : F) (ha : a ≠ 0) {M : F[X]}
    (hM : numer n a b c = gcdP n a b c * M) : IsCoprime M (den n a b c) := by
  refine IsCoprime.prod_right fun x _ ↦ ?_
  by_cases h0 : trAt n a b c x = 0
  · simp only [expo, h0, if_true]
    refine IsCoprime.pow_right ((irreducible_X_sub_C x).coprime_iff_not_dvd.2 fun hdvd ↦ ?_).symm
    have hN : X - C x ∣ numer n a b c := hM ▸ dvd_mul_of_dvd_right hdvd _
    rw [dvd_iff_isRoot, IsRoot.def, eval_numer, eval_frobY] at hN
    rw [trAt] at h0
    rw [h0, mul_zero, zero_add] at hN
    exact pow_ne_zero 2 ha hN
  · simp only [expo, h0, if_false, pow_zero, isCoprime_one_right]

open scoped Classical in
/-- Manin's value `d (P₀ - Q) = 2 m + 1`, where `m` counts the `x ∈ F` with `tr(f(x)/a²) = 0`. -/
theorem d_P₀_sub_Q (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (P₀ b c ha hq - Q ha b) =
      2 * Nat.card {x : F // trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} + 1 := by
  obtain ⟨M, hM⟩ := gcdP_dvd_numer (a := a) b c hq
  have hN0 : numer n a b c ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_numer b c ha hq]; omega)
  have hM0 : M ≠ 0 := fun h ↦ hN0 (by rwa [h, mul_zero] at hM)
  have hGι : algebraMap F[X] (RatFunc F) (gcdP n a b c) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 (gcdP_ne_zero b c)
  have hx : algebraMap F[X] (RatFunc F) (numer n a b c) /
      algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2) =
      algebraMap F[X] (RatFunc F) M / algebraMap F[X] (RatFunc F) (den n a b c) := by
    rw [hM, ← gcdP_mul_den, map_mul, map_mul, mul_div_mul_left _ _ hGι]
  obtain ⟨h1, h2⟩ := natDegree_num_denom_of_eq_div hM0 (den_ne_zero b c)
    (isCoprime_den b c ha hM) hx
  rw [x_P₀_sub_Q b c ha hq, h1, h2]
  have hdegN := natDegree_numer b c ha hq
  rw [hM, natDegree_mul (gcdP_ne_zero b c) hM0] at hdegN
  have hdegQ := congrArg natDegree (gcdP_mul_den (n := n) (a := a) b c)
  rw [natDegree_mul (gcdP_ne_zero b c) (den_ne_zero b c), natDegree_pow,
    natDegree_X_pow_sub_X Fintype.one_lt_card] at hdegQ
  have hden := natDegree_den (n := n) (a := a) b c
  simp only [trAt] at hden
  rw [max_eq_left (by omega)]
  omega

end Frobenius

/-! ### Solutions of `y² + a y = v` -/

/-- `tr(z² + z) = z ^ 2 ^ n + z` in characteristic two. -/
lemma trace_sq_add_self {R : Type*} [CommRing R] [CharP R 2] (n : ℕ) (z : R) :
    trace n (z ^ 2 + z) = z ^ 2 ^ n + z := by
  induction n with
  | zero =>
    simp only [trace, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one]
    linear_combination (-z) * CharTwo.two_eq_zero (R := R)
  | succ n ih =>
    rw [trace, Finset.sum_range_succ, ← trace, ih, add_pow_char_pow]
    have h1 : (z ^ 2) ^ 2 ^ n = z ^ 2 ^ (n + 1) := by ring
    rw [h1]
    linear_combination (z ^ 2 ^ n) * CharTwo.two_eq_zero (R := R)

section ArtinSchreier

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {a : F}

omit [Fintype F] in
/-- `y ↦ y² + a y` identifies exactly `y` and `y + a`. -/
private lemma sq_add_mul_eq_iff (y y' : F) :
    y' ^ 2 + a * y' = y ^ 2 + a * y ↔ y' = y ∨ y' = y + a := by
  constructor
  · intro h
    have h' : (y' - y) * (y' - (y + a)) = 0 := by
      linear_combination h + (y ^ 2 + a * y - a * y' - y * y') * CharTwo.two_eq_zero (R := F)
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact Or.inl (sub_eq_zero.1 h0)
    · exact Or.inr (sub_eq_zero.1 h0)
  · rintro (rfl | rfl)
    · rfl
    · linear_combination (a * y + a ^ 2) * CharTwo.two_eq_zero (R := F)

/-- A value `y² + a y` has trace `0` after division by `a²`. -/
private lemma trace_eq_zero_of_eq (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (y : F) :
    trace n (a⁻¹ ^ 2 * (y ^ 2 + a * y)) = 0 := by
  have h : a⁻¹ ^ 2 * (y ^ 2 + a * y) = (a⁻¹ * y) ^ 2 + a⁻¹ * y := by field_simp
  rw [h, trace_sq_add_self, ← hq, FiniteField.pow_card, CharTwo.add_self_eq_zero]

/-- The trace polynomial `tr(X / a²)`, whose roots are the values with trace `0`. -/
private lemma natDegree_tracePoly_le (n : ℕ) (a : F) :
    (trace n (C (a⁻¹ ^ 2) * X)).natDegree ≤ 2 ^ (n - 1) := by
  unfold trace
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ natDegree_pow_le.trans ?_
  have hi : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
  calc 2 ^ i * (C (a⁻¹ ^ 2) * X).natDegree ≤ 2 ^ i * 1 :=
        Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    _ ≤ 2 ^ (n - 1) := by rw [mul_one]; exact Nat.pow_le_pow_right two_pos hi

private lemma tracePoly_ne_zero (ha : a ≠ 0) (hn : 0 < n) : trace n (C (a⁻¹ ^ 2) * X) ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : F[X] ↦ p.coeff 1) h
  simp only [trace, finsetSum_coeff, mul_pow, ← C_pow, coeff_C_mul_X_pow, coeff_zero] at h1
  rw [Finset.sum_eq_single 0 (fun i _ hi ↦ by
      rw [if_neg (by have := Nat.one_lt_two_pow hi; omega)])
    (fun h0 ↦ absurd (Finset.mem_range.2 hn) h0)] at h1
  simp only [pow_zero, pow_one, ite_true] at h1
  exact pow_ne_zero 2 (inv_ne_zero ha) h1

variable [DecidableEq F]

/-- Every value of trace `0` is of the form `y² + a y`. -/
private lemma exists_sq_add_mul_eq (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) {v : F}
    (hv : trace n (a⁻¹ ^ 2 * v) = 0) : ∃ y, y ^ 2 + a * y = v := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Fintype.one_lt_card (α := F); rw [hq] at this; simp at this
    · exact h
  set φ : F → F := fun y ↦ y ^ 2 + a * y
  set Z : Finset F := Finset.univ.filter fun v ↦ trace n (a⁻¹ ^ 2 * v) = 0
  have hsub : Finset.univ.image φ ⊆ Z := fun w hw ↦ by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, trace_eq_zero_of_eq ha hq y⟩
  -- every fibre of `φ` over its image has two elements
  have hfib : ∀ w ∈ Finset.univ.image φ, (Finset.univ.filter fun y ↦ φ y = w).card = 2 := by
    intro w hw
    obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hw
    have : (Finset.univ.filter fun y ↦ φ y = φ y₀) = {y₀, y₀ + a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, φ]
      exact sq_add_mul_eq_iff y₀ y
    rw [this, Finset.card_pair (fun h ↦ ha (by linear_combination -h))]
  have himg : 2 * (Finset.univ.image φ).card = Fintype.card F := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_image φ Finset.univ,
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- the values of trace `0` are roots of a nonzero polynomial of degree `≤ q / 2`
  have hZ : 2 * Z.card ≤ Fintype.card F := by
    set P := trace n (C (a⁻¹ ^ 2) * X)
    have hP := tracePoly_ne_zero ha hn
    have hZP : Z ⊆ P.roots.toFinset := fun w hw ↦ by
      rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def, trace_eval]
      simpa [Z] using hw
    have h1 := (Finset.card_le_card hZP).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' P))
    have h2 : P.natDegree ≤ 2 ^ (n - 1) := natDegree_tracePoly_le n a
    have h3 : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ']; congr 1; omega
    omega
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hvZ : v ∈ Z := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  rw [← heq] at hvZ
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hvZ
  exact ⟨y, hy⟩

/-- **Artin–Schreier count.** `y² + a y = v` has `2` solutions if `tr(v / a²) = 0`, and none
otherwise. -/
theorem natCard_sq_add_mul_eq (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (v : F) :
    Nat.card {y : F // y ^ 2 + a * y = v} = if trace n (a⁻¹ ^ 2 * v) = 0 then 2 else 0 := by
  split_ifs with hv
  · obtain ⟨y₀, rfl⟩ := exists_sq_add_mul_eq ha hq hv
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun y ↦ y ^ 2 + a * y = y₀ ^ 2 + a * y₀) = {y₀, y₀ + a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact sq_add_mul_eq_iff y₀ y
    rw [this, Finset.card_pair (fun h ↦ ha (by linear_combination -h))]
  · rw [Nat.card_eq_zero]
    left
    exact ⟨fun ⟨y, hy⟩ ↦ hv (hy ▸ trace_eq_zero_of_eq ha hq y)⟩

/-- **Point count** for `Y² + a Y = f(X)`: `1 + 2 m` points, where `m` counts the `x ∈ F` with
`tr(f(x) / a²) = 0`. -/
theorem natCard_point_ss (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (b c : F) :
    Nat.card (ss a b c).toAffine.Point =
      1 + 2 * Nat.card {x : F // trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} := by
  rw [(ss a b c).toAffine.natCard_point_eq_one_add_equation
    (by rw [ss_Δ]; exact pow_ne_zero _ ha)]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦
    (ss a b c).toAffine.Equation x y), Nat.card_sigma]
  have hfib (x : F) : Nat.card {y : F // (ss a b c).toAffine.Equation x y} =
      if trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0 then 2 else 0 := by
    rw [← natCard_sq_add_mul_eq ha hq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y ↦ ?_)
    rw [Affine.equation_iff]
    simp only [ss, cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    constructor <;> intro h <;> linear_combination h
  simp only [hfib]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

end ArtinSchreier

/-! ### Hasse's bound for `Y² + a Y = X³ + b X + c` -/

/-- Two functions `ℤ → ℤ` with `f (m + 1) + f (m - 1) = 2 f m + 2` that agree at `0` and `1`
agree everywhere. -/
private lemma eq_of_rec {f g : ℤ → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ m, f (m + 1) + f (m - 1) = 2 * f m + 2)
    (hg : ∀ m, g (m + 1) + g (m - 1) = 2 * g m + 2) (n : ℤ) : f n = g n := by
  suffices h : f n = g n ∧ f (n + 1) = g (n + 1) from h.1
  induction n using Int.induction_on with
  | zero => exact ⟨h0, by rwa [zero_add]⟩
  | succ i ih =>
    have a := hf ((i : ℤ) + 1)
    have b := hg ((i : ℤ) + 1)
    rw [add_sub_cancel_right] at a b
    exact ⟨ih.2, by omega⟩
  | pred i ih =>
    rw [sub_add_cancel]
    exact ⟨by linarith [hf (-(i : ℤ)), hg (-(i : ℤ)), ih.1], ih.1⟩

section Bound

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] [DecidableEq F] {n : ℕ} {a : F}

open scoped Classical in
/-- Manin's closed form: `d (P₀ - m • Q) = m² + S m + q` with `S = 2 N - q`, where `N` counts the
`x ∈ F` with `tr(f(x) / a²) = 0`. -/
theorem d_P₀_sub_zsmul_Q (b c : F) (ha : a ≠ 0) (hq : Fintype.card F = 2 ^ n) (m : ℤ) :
    (d (P₀ b c ha hq - m • Q ha b) : ℤ) = m ^ 2 +
      (2 * Nat.card {x : F // trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} -
        Fintype.card F : ℤ) * m + Fintype.card F := by
  refine eq_of_rec (f := fun m ↦ (d (P₀ b c ha hq - m • Q ha b) : ℤ))
    (g := fun m ↦ m ^ 2 + (2 * Nat.card {x : F // trace n (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} -
        Fintype.card F : ℤ) * m + Fintype.card F)
    (by simp only [zero_zsmul, sub_zero, d_P₀ b c ha hq]; ring)
    (by simp only [one_zsmul, d_P₀_sub_Q b c ha hq]; push_cast; ring)
    (fun m ↦ ?_) (fun _ ↦ by ring) m
  have h := parallelogram ha (P₀ b c ha hq - m • Q ha b) (Q ha b)
  have e1 : P₀ b c ha hq - m • Q ha b + Q ha b = P₀ b c ha hq - (m - 1) • Q ha b := by
    rw [sub_zsmul, one_zsmul]; abel
  have e2 : P₀ b c ha hq - m • Q ha b - Q ha b = P₀ b c ha hq - (m + 1) • Q ha b := by
    rw [add_zsmul, one_zsmul]; abel
  rw [d_Q ha b, e1, e2] at h
  omega

/-- **Hasse's bound** for `Y² + a Y = X³ + b X + c` over a finite field of characteristic two:
`(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_ss (ha : a ≠ 0) (b c : F) :
    ((Nat.card (ss a b c).toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := by
  obtain ⟨n, -, hq⟩ := FiniteField.card F 2
  have hcount := natCard_point_ss ha hq b c
  have hkey := d_P₀_sub_zsmul_Q b c ha hq
  generalize Nat.card {x : F // trace (n : ℕ) (a⁻¹ ^ 2 * (cubic b c).eval x) = 0} = N
    at hcount hkey
  -- `q = 2 q'` is even, so `S = 2 (N - q')`; evaluating at `m = q' - N` gives `S² ≤ 4 q`
  have hq' : (Fintype.card F : ℤ) = 2 * 2 ^ ((n : ℕ) - 1) := by
    rw [hq]; push_cast; rw [← pow_succ']; congr 1; have := n.pos; omega
  have h0 : (0 : ℤ) ≤ (2 ^ ((n : ℕ) - 1) - (N : ℤ)) ^ 2 +
      (2 * N - Fintype.card F) * (2 ^ ((n : ℕ) - 1) - N) + Fintype.card F := by
    rw [← hkey]; exact Nat.cast_nonneg _
  rw [hcount]; push_cast
  nlinarith [h0, hq']

end Bound

end WeierstrassCurve.Manin.CharTwo

namespace WeierstrassCurve

open Manin.CharTwo

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

/-- A curve in the normal form `a₁ = a₂ = 0` is `Y² + a₃ Y = X³ + a₄ X + a₆`. -/
private lemma eq_ss_of_isCharTwoJEqZeroNF (W : WeierstrassCurve F) [W.IsCharTwoJEqZeroNF] :
    W = ss W.a₃ W.a₄ W.a₆ := by
  ext <;> simp [ss, a₁_of_isCharTwoJEqZeroNF, a₂_of_isCharTwoJEqZeroNF]

/-- **Hasse's bound** for a curve in the characteristic-two normal form with `j = 0`. -/
theorem hasse_bound_of_isCharTwoJEqZeroNF [DecidableEq F] (W : WeierstrassCurve F)
    [W.IsElliptic] [W.IsCharTwoJEqZeroNF] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  have ha : W.a₃ ≠ 0 := by
    have h := W.isUnit_Δ.ne_zero
    rw [Δ_of_isCharTwoJEqZeroNF_of_char_two] at h
    exact fun h0 ↦ h (by rw [h0]; ring)
  rw [eq_ss_of_isCharTwoJEqZeroNF W]
  exact hasse_bound_ss ha _ _

/-- **Hasse's bound for supersingular curves in characteristic two**: an elliptic curve with
`j = 0` over a finite field of characteristic two with `q` elements has
`(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_of_j_eq_zero (W : WeierstrassCurve F) [W.IsElliptic] (hj : W.j = 0) :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  classical
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharTwoNF
  have hcard : Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point :=
    Nat.card_congr (variableChangePointEquiv C W).toEquiv
  rw [← hcard]
  rcases hC with _ | _
  · exact absurd (by rw [variableChange_j, hj] : (C • W).j = 0)
      (j_ne_zero_of_isCharTwoJNeZeroNF_of_char_two (C • W))
  · exact hasse_bound_of_isCharTwoJEqZeroNF (C • W)

end WeierstrassCurve

end
end

-- ===== HasseCharTwoOrdinary.lean =====

/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

/-!
# Manin's proof of Hasse's bound in characteristic two: ordinary curves

Work in progress. Over a field of characteristic two, a curve with `j ≠ 0` has the normal form
`Y² + X Y = f(X)` with `f = X³ + a X² + e` and `e ≠ 0`. Its twist over `k(T)` by the
Artin–Schreier extension `s² + T s = f(T)` is `Y² + X Y = X³ + (a + f(T) / T²) X² + e`. Scaling
`(x, y) ↦ (T² x, T³ y)` gives the model `Y² + T X Y = X³ + (T³ + e) X² + e T⁶` over `k[T]`,
whose `b`-invariants are those of `Y² + X Y = X³ + e` times `T²`, `T⁴`, `T⁶`, `T⁸`. Manin's
height is read on `x / T²`.

## References

* M. Soeten, *Hasse's Theorem on Elliptic Curves*, master's thesis, University of Groningen (2013),
  Chapter 5 and Appendix B.2.
-/

section

noncomputable section

open Polynomial

namespace WeierstrassCurve.Manin.CharTwo.Ordinary

section General

variable {k : Type*} [Field k]

/-- The curve `Y² + X Y = X³ + a X² + e`. -/
def curve (a e : k) : WeierstrassCurve k := ⟨1, a, 0, 0, e⟩

/-- The scaled twist `Y² + T X Y = X³ + (T³ + e) X² + e T⁶` over `k[T]`. -/
def twistPoly (e : k) : WeierstrassCurve k[X] := ⟨X, X ^ 3 + C e, 0, 0, C e * X ^ 6⟩

/-- The twist over `k(T) = RatFunc k`. -/
def twist (e : k) : WeierstrassCurve (RatFunc k) :=
  (twistPoly e).map (algebraMap k[X] (RatFunc k))

variable [CharP k 2]

lemma curve_Δ (a e : k) : (curve a e).Δ = e := by
  simp only [Δ, b₂, b₄, b₆, b₈, curve]
  linear_combination ((-6) * a * e + (-24) * a ^ 2 * e + (-32) * a ^ 3 * e + (-1) * e +
    (-216) * e ^ 2) * CharTwo.two_eq_zero (R := k)

lemma twistPoly_Δ (e : k) : (twistPoly e).Δ = C e * X ^ 12 := by
  simp only [Δ, b₂, b₄, b₆, b₈, twistPoly]
  linear_combination ((-32) * X ^ 6 * C e ^ 4 + (-24) * X ^ 8 * C e ^ 3 + (-96) * X ^ 9 * C e ^ 3 +
    (-6) * X ^ 10 * C e ^ 2 + (-48) * X ^ 11 * C e ^ 2 + (-1) * X ^ 12 * C e +
    (-312) * X ^ 12 * C e ^ 2 + (-6) * X ^ 13 * C e + (-24) * X ^ 14 * C e +
    (-32) * X ^ 15 * C e) * CharTwo.two_eq_zero (R := k[X])

variable {e : k}

lemma twistPoly_Δ_ne_zero (he : e ≠ 0) : (twistPoly e).Δ ≠ 0 := by
  rw [twistPoly_Δ]
  exact mul_ne_zero (C_ne_zero.2 he) (pow_ne_zero _ X_ne_zero)

/-- A solution over `k[T]` is a nonsingular point of the twist over `k(T)`. -/
lemma nonsingular_of_equation (he : e ≠ 0) {x y : k[X]}
    (h : (twistPoly e).toAffine.Equation x y) :
    (twist e).toAffine.Nonsingular (algebraMap k[X] (RatFunc k) x)
      (algebraMap k[X] (RatFunc k) y) :=
  ((twistPoly e).toAffine.map_nonsingular (RatFunc.algebraMap_injective k) _ _).2
    ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (twistPoly_Δ_ne_zero he)).1 h)

variable (e) in
/-- `Q = (T³, 0)` lies on the twist (it is `(T, 0)` before scaling). -/
lemma equation_Q : (twistPoly e).toAffine.Equation (X ^ 3) 0 := by
  rw [Affine.equation_iff]
  simp only [twistPoly]
  linear_combination ((-1) * X ^ 6 * C e + (-1) * X ^ 9) * CharTwo.two_eq_zero (R := k[X])

/-- The point `Q = (T³, 0)` of the twist. -/
def Q (he : e ≠ 0) : (twist e).toAffine.Point :=
  .some _ _ (nonsingular_of_equation he (equation_Q e))

/-! ### Manin's height on `x / T²` -/

omit [CharP k 2] in
private lemma algebraMap_X_sq_ne_zero : algebraMap k[X] (RatFunc k) (X ^ 2) ≠ 0 :=
  (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (pow_ne_zero _ X_ne_zero)

/-- The reduced pair `(num, denom)` of `x / T²`, and `(1, 0)` at infinity. -/
def xPair : (twist e).toAffine.Point → k[X] × k[X]
  | .zero => (1, 0)
  | .some x _ _ => ((x / algebraMap k[X] (RatFunc k) (X ^ 2)).num,
      (x / algebraMap k[X] (RatFunc k) (X ^ 2)).denom)

/-- Manin's height: `max (deg r) (deg s)` for `x / T² = r / s` in lowest terms, `0` at
infinity. -/
def d (P : (twist e).toAffine.Point) : ℕ :=
  max (xPair P).1.natDegree (xPair P).2.natDegree

lemma d_some_eq_of_div {x y : RatFunc k} (h : (twist e).toAffine.Nonsingular x y)
    {r : RatFunc k} (hx : x / algebraMap k[X] (RatFunc k) (X ^ 2) = r) :
    d (.some x y h) = max r.num.natDegree r.denom.natDegree := by
  simp only [d, xPair, hx]

/-- A point with `x`-coordinate `T² f` for a polynomial `f` has height `deg f`. -/
lemma d_some_of_x_eq {x y : RatFunc k} (h : (twist e).toAffine.Nonsingular x y) (f : k[X])
    (hx : x = algebraMap k[X] (RatFunc k) (X ^ 2 * f)) : d (.some x y h) = f.natDegree := by
  rw [d_some_eq_of_div h (r := algebraMap k[X] (RatFunc k) f)
    (by rw [hx, map_mul, mul_div_cancel_left₀ _ algebraMap_X_sq_ne_zero]),
    RatFunc.num_algebraMap, RatFunc.denom_algebraMap, natDegree_one]
  exact max_eq_left (Nat.zero_le _)

lemma d_Q (he : e ≠ 0) : d (Q he) = 1 := by
  rw [Q, d_some_of_x_eq _ X (congrArg _ (pow_succ X 2)), natDegree_X]

lemma isCoprime_xPair (P : (twist e).toAffine.Point) : IsCoprime (xPair P).1 (xPair P).2 := by
  cases P with
  | zero => exact isCoprime_one_left
  | some x y h => exact RatFunc.isCoprime_num_denom _

/-! ### The parallelogram law -/

variable (e) in
/-- The `b`-invariants of the twist are those of `Y² + X Y = X³ + e` times `T²`, `T⁴`, `T⁶`,
`T⁸` (in characteristic two). -/
private lemma twistPoly_b₂ : (twistPoly e).b₂ = X ^ 2 * C (curve 0 e).b₂ := by
  simp only [b₂, twistPoly, curve, one_pow, mul_zero, add_zero, C_1, mul_one]
  linear_combination 2 * (X ^ 3 + C e) * CharTwo.two_eq_zero (R := k[X])

variable (e) in
private lemma twistPoly_b₄ : (twistPoly e).b₄ = X ^ 4 * C (curve 0 e).b₄ := by
  simp [b₄, twistPoly, curve]

variable (e) in
private lemma twistPoly_b₆ : (twistPoly e).b₆ = X ^ 6 * C (curve 0 e).b₆ := by
  simp only [b₆, twistPoly, curve, map_add, map_pow, map_mul, map_ofNat, map_zero]
  ring

variable (e) in
private lemma twistPoly_b₈ : (twistPoly e).b₈ = X ^ 8 * C (curve 0 e).b₈ := by
  simp only [b₈, twistPoly, curve, map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero,
    map_one]
  linear_combination 2 * (X ^ 3 + C e) * (C e * X ^ 6) * CharTwo.two_eq_zero (R := k[X])

/-- The components of `addSubMap` are homogeneous quadratics. -/
private lemma eval₂_smul_addSubMap {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) (f : R →+* S) (c : S) (v : Fin 3 → S) (j : Fin 3) :
    MvPolynomial.eval₂ f (c • v) (W.addSubMap j) =
      c ^ 2 * MvPolynomial.eval₂ f v (W.addSubMap j) := by
  fin_cases j <;> simp [addSubMap] <;> ring

omit [CharP k 2] in
/-- The diagonal `![1, T², T⁴]` of the conjugation `Λ` between the twist and
`Y² + X Y = X³ + e`. -/
private def twistScale : Fin 3 → RatFunc k :=
  ![1, algebraMap k[X] (RatFunc k) (X ^ 2), algebraMap k[X] (RatFunc k) (X ^ 2) ^ 2]

variable (e) in
/-- The add-sub map of `Y² + X Y = X³ + e` at `Λ u` is `Λ` applied to the add-sub map of the
twist at `u`. -/
private lemma eval₂_addSubMap_twistScale (u : Fin 3 → RatFunc k) (j : Fin 3) :
    MvPolynomial.eval₂ ((algebraMap k[X] (RatFunc k)).comp C)
        (fun i ↦ twistScale i * u i) ((curve 0 e).addSubMap j) =
      twistScale j * MvPolynomial.eval u ((twist e).addSubMap j) := by
  rw [twist, addSubMap_map, MvPolynomial.eval_map]
  have h2 := twistPoly_b₂ e
  have h4 := twistPoly_b₄ e
  have h6 := twistPoly_b₆ e
  have h8 := twistPoly_b₈ e
  fin_cases j <;> simp [addSubMap, twistScale, h2, h4, h6, h8, map_ofNat] <;> ring

/-- `(xRep P 0, T² · xRep P 1)` is a nonzero multiple of the reduced pair `xPair P`. -/
private lemma exists_xRep_eq (P : (twist e).toAffine.Point) :
    ∃ l : RatFunc k, l ≠ 0 ∧ P.xRep 0 = l * algebraMap k[X] (RatFunc k) (xPair P).1 ∧
      algebraMap k[X] (RatFunc k) (X ^ 2) * P.xRep 1 =
        l * algebraMap k[X] (RatFunc k) (xPair P).2 := by
  cases P with
  | zero => exact ⟨1, one_ne_zero, by simp [← Affine.Point.zero_def, xPair],
      by simp [← Affine.Point.zero_def, xPair]⟩
  | some x y h =>
    simp only [Affine.Point.xRep_some, xPair, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one]
    have hD := algebraMap_X_sq_ne_zero (k := k)
    set z := x / algebraMap k[X] (RatFunc k) (X ^ 2)
    have hb : algebraMap k[X] (RatFunc k) z.denom ≠ 0 :=
      (map_ne_zero_iff _ (RatFunc.algebraMap_injective k)).2 (RatFunc.denom_ne_zero _)
    refine ⟨algebraMap k[X] (RatFunc k) (X ^ 2) / algebraMap k[X] (RatFunc k) z.denom,
      div_ne_zero hD hb, ?_, by field_simp⟩
    rw [show x = algebraMap k[X] (RatFunc k) (X ^ 2) * z by dsimp [z]; field_simp]
    conv_lhs => rw [← RatFunc.num_div_denom z]
    field_simp

/-- `Λ · sym2x P P'` is a nonzero multiple of the primitive triple of the reduced pairs. -/
private lemma exists_twistScale_sym2x (P P' : (twist e).toAffine.Point) :
    ∃ c : RatFunc k, c ≠ 0 ∧ (fun i ↦ twistScale i * P.sym2x P' i) =
      c • fun i ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair P).1 (xPair P).2 (xPair P').1 (xPair P').2 i) := by
  obtain ⟨l, hl, h0, h1⟩ := exists_xRep_eq P
  obtain ⟨l', hl', h0', h1'⟩ := exists_xRep_eq P'
  refine ⟨l * l', mul_ne_zero hl hl', ?_⟩
  funext i
  fin_cases i
  · simp [twistScale, Affine.Point.sym2x_eq, sym2Pair, h0, h0']
    ring
  · simp only [twistScale, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Affine.Point.sym2x_eq, Nat.succ_eq_add_one, Nat.reduceAdd, sym2Pair, Pi.smul_apply, map_add,
      map_mul, smul_eq_mul]
    linear_combination P'.xRep 0 * h1 + P.xRep 0 * h1' +
      l' * algebraMap k[X] (RatFunc k) (xPair P').2 * h0 +
      l * algebraMap k[X] (RatFunc k) (xPair P).2 * h0'
  · simp only [twistScale, Fin.reduceFinMk, Matrix.cons_val, Affine.Point.sym2x_eq,
      Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, sym2Pair, Pi.smul_apply, map_mul,
      smul_eq_mul]
    linear_combination (algebraMap k[X] (RatFunc k) (X ^ 2) * P'.xRep 1) * h1 +
      l * algebraMap k[X] (RatFunc k) (xPair P).2 * h1'

open scoped Classical in
/-- Stoll's identity conjugated by `Λ`. -/
private lemma exists_smul_eq_addSubMap (P P' : (twist e).toAffine.Point) :
    ∃ s : RatFunc k, s • (fun j ↦ algebraMap k[X] (RatFunc k)
        (sym2Pair (xPair (P + P')).1 (xPair (P + P')).2 (xPair (P - P')).1
          (xPair (P - P')).2 j)) =
      fun j ↦ algebraMap k[X] (RatFunc k) (MvPolynomial.eval
        (sym2Pair (xPair P).1 (xPair P).2 (xPair P').1 (xPair P').2)
        (((curve 0 e).map C).addSubMap j)) := by
  obtain ⟨t, -, hts⟩ := Affine.Point.sym2x_add_sub_eq_addSubMap_sym2x P P'
  obtain ⟨c, hc, hcS⟩ := exists_twistScale_sym2x P P'
  obtain ⟨c', -, hcS'⟩ := exists_twistScale_sym2x (P + P') (P - P')
  refine ⟨t * c' / c ^ 2, funext fun j ↦ ?_⟩
  have h2 := congrFun hcS' j
  simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 hc), addSubMap_map, MvPolynomial.eval_map,
    MvPolynomial.eval₂_comp_left, mul_comm _ (c ^ 2), ← eval₂_smul_addSubMap, Function.comp_def,
    ← hcS, eval₂_addSubMap_twistScale, ← congrFun hts j, mul_assoc t, ← h2]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

open scoped Classical in
/-- **Manin's parallelogram law** on the ordinary twist. -/
theorem parallelogram (he : e ≠ 0) (P P' : (twist e).toAffine.Point) :
    d (P + P') + d (P - P') = 2 * d P + 2 * d P' := by
  obtain ⟨s, hs⟩ := exists_smul_eq_addSubMap P P'
  have hΔ : (curve 0 e).Δ ≠ 0 := by rw [curve_Δ]; exact he
  have hw := isPrim_sym2Pair (isCoprime_xPair P) (isCoprime_xPair P')
  have h := hgt_eq_of_smul_eq
    (isPrim_sym2Pair (isCoprime_xPair (P + P')) (isCoprime_xPair (P - P')))
    (isPrim_addSubMap (curve 0 e) hΔ hw) hs
  rw [hgt_addSubMap _ hΔ hw, hgt_sym2Pair (isCoprime_xPair _) (isCoprime_xPair _),
    hgt_sym2Pair (isCoprime_xPair _) (isCoprime_xPair _)] at h
  simp only [d]
  omega

/-! ### The `y`-coordinate of the Frobenius point -/

variable (e) in
/-- The cubic `f = X³ + a X² + e`. -/
def cubic (a : k) : k[X] := X ^ 3 + C a * X ^ 2 + C e

variable (e) in
/-- `h₀ = 0`, `h_{m+1} = h_m² + T ^ (2 ^ (m + 1) - 2) f`; for `q = 2 ^ n`, `T³ h_n` is the
`y`-coordinate of the Frobenius point. -/
def hSeq (a : k) : ℕ → k[X]
  | 0 => 0
  | m + 1 => hSeq a m ^ 2 + X ^ (2 ^ (m + 1) - 2) * cubic e a

variable (e) in
/-- `h_m² + T^(2^m) h_m = f ^ 2 ^ m + T ^ (2 ^ (m + 1) - 2) f` in characteristic two. -/
lemma hSeq_sq_add (a : k) (m : ℕ) :
    hSeq e a m ^ 2 + X ^ 2 ^ m * hSeq e a m =
      cubic e a ^ 2 ^ m + X ^ (2 ^ (m + 1) - 2) * cubic e a := by
  induction m with
  | zero =>
    rw [show (2 : ℕ) ^ (0 + 1) - 2 = 0 by norm_num]
    simp [hSeq, CharTwo.add_self_eq_zero]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h2 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by rw [pow_succ, pow_succ]; ring
    have h3 := Nat.one_le_two_pow (n := m)
    have hA : (X : k[X]) ^ (2 ^ (m + 1 + 1) - 2) = (X ^ 2 ^ m) ^ 2 * X ^ (2 ^ (m + 1) - 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    have hB : (X : k[X]) ^ 2 ^ (m + 1) = (X ^ 2 ^ m) ^ 2 := by rw [← pow_mul, pow_succ]
    have hC : cubic e a ^ 2 ^ (m + 1) = (cubic e a ^ 2 ^ m) ^ 2 := by rw [← pow_mul, pow_succ]
    simp only [hSeq]
    rw [hA, hB, hC]
    linear_combination (hSeq e a m ^ 2 + X ^ 2 ^ m * hSeq e a m + cubic e a ^ 2 ^ m +
        X ^ (2 ^ (m + 1) - 2) * cubic e a) * ih +
      ((-1) * X ^ 2 ^ m * hSeq e a m ^ 3 +
        X ^ (2 ^ (m + 1) - 2) * cubic e a ^ 2 ^ m * cubic e a +
        X ^ (2 ^ (m + 1) - 2) * cubic e a * hSeq e a m ^ 2 +
        (X ^ (2 ^ (m + 1) - 2)) ^ 2 * cubic e a ^ 2) * CharTwo.two_eq_zero (R := k[X])

end General

/-! ### The Frobenius point `P₀` -/

section Frobenius

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {n : ℕ} {e : F}

/-- `f^q = f(T^q)` over `F`. -/
private lemma cubic_pow_card (a e : F) :
    cubic e a ^ Fintype.card F =
      (X ^ Fintype.card F) ^ 3 + C a * (X ^ Fintype.card F) ^ 2 + C e := by
  rw [← FiniteField.Polynomial.expand_card]
  simp [cubic]

/-- The key identity `h² + T^q h = f(T^q) + T^(2q - 2) f` for `h = h_n`, `q = 2 ^ n`. -/
private lemma hSeq_core (a e : F) (hq : Fintype.card F = 2 ^ n) :
    hSeq e a n ^ 2 + X ^ Fintype.card F * hSeq e a n =
      (X ^ Fintype.card F) ^ 3 + C a * (X ^ Fintype.card F) ^ 2 + C e +
        X ^ (2 ^ (n + 1) - 2) * cubic e a := by
  have h := hSeq_sq_add e a n
  rw [← hq, cubic_pow_card] at h
  exact h

private lemma X_pow_sub_two_mul (hq : Fintype.card F = 2 ^ n) :
    (X : F[X]) ^ (2 ^ (n + 1) - 2) * X ^ 2 = (X ^ Fintype.card F) ^ 2 := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have h3 := Nat.one_le_two_pow (n := n)
  rw [← pow_add, ← pow_mul, hq]
  congr 1
  omega

/-- `P₀ = (T^(q+2), T³ h)` lies on the twist over `F[T]`. -/
lemma equation_P₀ (a : F) (hq : Fintype.card F = 2 ^ n) :
    (twistPoly e).toAffine.Equation (X ^ (Fintype.card F + 2)) (X ^ 3 * hSeq e a n) := by
  have hcore := hSeq_core a e hq
  have hE := X_pow_sub_two_mul hq
  rw [Affine.equation_iff]
  simp only [twistPoly]
  rw [pow_add]
  simp only [cubic] at hcore hE ⊢
  linear_combination X ^ 6 * hcore + X ^ 4 * (X ^ 3 + C a * X ^ 2 + C e) * hE +
    (C a * (X ^ Fintype.card F) ^ 2 * X ^ 6) * CharTwo.two_eq_zero (R := F[X])

/-- The Frobenius point `P₀ = (T^(q+2), T³ h)` of the twist. -/
def P₀ (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) : (twist e).toAffine.Point :=
  .some _ _ (nonsingular_of_equation he (equation_P₀ a hq))

/-- `d P₀ = q`. -/
theorem d_P₀ (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (P₀ a he hq) = Fintype.card F := by
  rw [P₀, d_some_of_x_eq _ (X ^ Fintype.card F) (congrArg _ (by rw [pow_add, mul_comm])),
    natDegree_X_pow]

/-- The numerator of `x(P₀ - Q) / T²` over `T² (T^q - T)²`, as given by the group law. -/
private def numGL (a e : F) (n : ℕ) : F[X] :=
  X ^ 2 * (hSeq e a n + X) ^ 2 + X ^ 2 * (hSeq e a n + X) * (X ^ Fintype.card F - X) -
    (X ^ 3 + C e) * (X ^ Fintype.card F - X) ^ 2 -
    X ^ 2 * (X ^ Fintype.card F + X) * (X ^ Fintype.card F - X) ^ 2

/-- The reduced numerator `T (T^(2q) + T^(q+1) + T^q + h)` of `x(P₀ - Q) / T²` over
`(T^q - T)²`. -/
private def numO (a e : F) (n : ℕ) : F[X] :=
  X * ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F + hSeq e a n)

/-- In characteristic two, `numGL = T² · numO`. -/
private lemma numGL_eq (a e : F) (hq : Fintype.card F = 2 ^ n) :
    numGL a e n = X ^ 2 * numO a e n := by
  have hcore := hSeq_core a e hq
  have hE := X_pow_sub_two_mul hq
  simp only [numGL, numO, cubic] at hcore hE ⊢
  linear_combination X ^ 2 * hcore - (X ^ 3 + C a * X ^ 2 + C e) * hE +
    (X ^ (2 ^ (n + 1) - 2) * X ^ 2 * C e + X ^ (2 ^ (n + 1) - 2) * X ^ 4 * C a +
      X ^ (2 ^ (n + 1) - 2) * X ^ 5 + X ^ Fintype.card F * X * C e + X ^ Fintype.card F * X ^ 4 -
      (X ^ Fintype.card F) ^ 2 * X ^ 3 - (X ^ Fintype.card F) ^ 2 * C e - X ^ 5) *
      CharTwo.two_eq_zero (R := F[X])

open scoped Classical in
/-- The group law on the twist: `x(P₀ - Q) / T² = numO / (T^q - T)²`. -/
private lemma x_P₀_sub_Q (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (P₀ a he hq - Q he) = max
      (algebraMap F[X] (RatFunc F) (numO a e n) /
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)).num.natDegree
      (algebraMap F[X] (RatFunc F) (numO a e n) /
        algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2)).denom.natDegree := by
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hQ : (X ^ Fintype.card F - X : F[X]) ≠ 0 := X_pow_sub_X_ne_zero hq1
  have hQι : algebraMap F[X] (RatFunc F) (X ^ Fintype.card F - X) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 hQ
  have hXι : algebraMap F[X] (RatFunc F) X ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 X_ne_zero
  have hx : algebraMap F[X] (RatFunc F) (X ^ (Fintype.card F + 2)) ≠
      algebraMap F[X] (RatFunc F) (X ^ 3) := by
    intro h
    have h' := RatFunc.algebraMap_injective _ h
    have := congrArg natDegree h'
    rw [natDegree_X_pow, natDegree_X_pow] at this
    omega
  rw [P₀, Q, sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx]
  refine d_some_eq_of_div _ ?_
  rw [Affine.slope_of_X_ne hx]
  have hX2ι : algebraMap F[X] (RatFunc F) (X ^ 2) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 (pow_ne_zero 2 X_ne_zero)
  have hnum : algebraMap F[X] (RatFunc F) (numO a e n) =
      algebraMap F[X] (RatFunc F) (numGL a e n) / algebraMap F[X] (RatFunc F) (X ^ 2) := by
    rw [numGL_eq a e hq, map_mul, mul_div_cancel_left₀ _ hX2ι]
  have hD : algebraMap F[X] (RatFunc F) X ^ Fintype.card F - algebraMap F[X] (RatFunc F) X ≠ 0 :=
    by simpa only [map_sub, map_pow] using hQι
  have hsub : algebraMap F[X] (RatFunc F) X ^ (Fintype.card F + 2) -
      algebraMap F[X] (RatFunc F) X ^ 3 ≠ 0 := by
    rw [show algebraMap F[X] (RatFunc F) X ^ (Fintype.card F + 2) -
        algebraMap F[X] (RatFunc F) X ^ 3 = algebraMap F[X] (RatFunc F) X ^ 2 *
          (algebraMap F[X] (RatFunc F) X ^ Fintype.card F - algebraMap F[X] (RatFunc F) X) by
        ring]
    exact mul_ne_zero (pow_ne_zero 2 hXι) hD
  rw [hnum]
  simp only [Affine.addX, Affine.negY, twist, map_a₁, map_a₂, map_a₃, twistPoly, map_zero,
    zero_mul, sub_zero, numGL, map_mul, map_pow, map_sub, map_add]
  field_simp
  ring

/-! ### Degrees and values -/

omit [Fintype F] in
private lemma natDegree_cubic_le (a e : F) : (cubic e a).natDegree ≤ 3 := by
  unfold cubic
  compute_degree!

omit [Fintype F] in
/-- `2 deg h_m ≤ 3 · 2 ^ m`. -/
private lemma natDegree_hSeq_le (a e : F) (m : ℕ) : 2 * (hSeq e a m).natDegree ≤ 3 * 2 ^ m := by
  induction m with
  | zero => simp [hSeq]
  | succ m ih =>
    have hf := natDegree_cubic_le a e
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h3 := Nat.one_le_two_pow (n := m)
    simp only [hSeq]
    have hA := natDegree_pow_le (p := hSeq e a m) (n := 2)
    have hB : (X ^ (2 ^ (m + 1) - 2) * cubic e a).natDegree ≤ 2 ^ (m + 1) - 2 + 3 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have := natDegree_add_le (hSeq e a m ^ 2) (X ^ (2 ^ (m + 1) - 2) * cubic e a)
    omega

omit [Fintype F] in
/-- In characteristic two, `tr_{m+1}(u) = tr_m(u)² + u`. -/
private lemma trace_succ' (m : ℕ) (u : F) : trace (m + 1) u = trace m u ^ 2 + u := by
  have h := trace_sq_add m u
  rw [trace, Finset.sum_range_succ, ← trace]
  linear_combination -h + (trace m u - u) * CharTwo.two_eq_zero (R := F)

omit [Fintype F] in
/-- `h_m(c) = c ^ 2 ^ m · tr_m(f(c) / c²)` for `c ≠ 0`. -/
private lemma eval_hSeq (a e : F) {c : F} (hc : c ≠ 0) (m : ℕ) :
    (hSeq e a m).eval c = c ^ 2 ^ m * trace m (c⁻¹ ^ 2 * (cubic e a).eval c) := by
  induction m with
  | zero => simp [hSeq, trace]
  | succ m ih =>
    have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    have h3 := Nat.one_le_two_pow (n := m)
    have hpow : c ^ (2 ^ (m + 1) - 2) = c ^ 2 ^ (m + 1) * c⁻¹ ^ 2 := by
      rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero 2 hc), ← pow_add]; congr 1; omega
    simp only [hSeq, eval_add, eval_pow, eval_mul, eval_X, ih, trace_succ', hpow]
    ring

omit [Fintype F] in
/-- `h_m(0) ≠ 0` for `m ≥ 1`. -/
private lemma eval_hSeq_zero_ne (a : F) (he : e ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (hSeq e a m).eval 0 ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp [hSeq, cubic, he]
    · have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
      have h3 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hpos
      have hz : (0 : F) ^ (2 ^ (m + 1) - 2) = 0 := zero_pow (by omega)
      simp only [hSeq, eval_add, eval_pow, eval_mul, eval_X, hz, zero_mul, add_zero]
      exact pow_ne_zero 2 (ih hpos)

/-- `deg numO = 2 q + 1`. -/
private lemma natDegree_numO (a e : F) (hq : Fintype.card F = 2 ^ n) :
    (numO a e n).natDegree = 2 * Fintype.card F + 1 := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hh := natDegree_hSeq_le a e n
  rw [← hq] at hh
  have hR : (X ^ Fintype.card F * X + (X ^ Fintype.card F + hSeq e a n)).natDegree ≤
      2 * Fintype.card F - 1 := by
    refine natDegree_add_le_of_degree_le ?_ (natDegree_add_le_of_degree_le ?_ ?_)
    · rw [← pow_succ, natDegree_X_pow]; omega
    · rw [natDegree_X_pow]; omega
    · omega
  have hM : ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F +
      hSeq e a n).natDegree = 2 * Fintype.card F := by
    have hsq : ((X : F[X]) ^ Fintype.card F) ^ 2 = X ^ (2 * Fintype.card F) := by
      rw [← pow_mul, mul_comm]
    rw [add_assoc, add_assoc, hsq, natDegree_add_eq_left_of_natDegree_lt] <;>
      rw [natDegree_X_pow]
    omega
  have hM0 : ((X ^ Fintype.card F) ^ 2 + X ^ Fintype.card F * X + X ^ Fintype.card F +
      hSeq e a n) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hM]; omega)
  rw [numO, natDegree_mul X_ne_zero hM0, natDegree_X, hM]
  ring

/-- `numO(c) = c (c + h(c))` on `F`. -/
private lemma eval_numO (a e c : F) :
    (numO a e n).eval c = c * (c + (hSeq e a n).eval c) := by
  simp only [numO, eval_mul, eval_add, eval_pow, eval_X, FiniteField.pow_card]
  linear_combination c * c ^ 2 * CharTwo.two_eq_zero (R := F)

/-- `h(c) = c · tr(f(c) / c²)` for `c ≠ 0`, `q = 2 ^ n`. -/
private lemma eval_hSeq_card (a e : F) (hq : Fintype.card F = 2 ^ n) {c : F} (hc : c ≠ 0) :
    (hSeq e a n).eval c = c * trace n (c⁻¹ ^ 2 * (cubic e a).eval c) := by
  rw [eval_hSeq a e hc, ← hq, FiniteField.pow_card]

/-! ### The height of `P₀ - Q` -/

variable [DecidableEq F]

/-- The trace value `tr(f(c) / c²) ∈ {0, 1}`. -/
def trO (n : ℕ) (a e c : F) : F := trace n (c⁻¹ ^ 2 * (cubic e a).eval c)

/-- `1` at `c = 0`, and `2` or `0` elsewhere according to `tr(f(c)/c²)`: the exponent of `T - c`
in the reduced denominator of `x(P₀ - Q) / T²`, and the number of points of the curve over `c`. -/
def expoO (n : ℕ) (a e c : F) : ℕ :=
  (if c = 0 then 1 else 0) + (if c ≠ 0 ∧ trO n a e c = 0 then 2 else 0)

private def denO (n : ℕ) (a e : F) : F[X] := ∏ c, (X - C c) ^ expoO n a e c

private def gcdO (n : ℕ) (a e : F) : F[X] := ∏ c, (X - C c) ^ (2 - expoO n a e c)

private lemma expoO_le_two (a e c : F) : expoO n a e c ≤ 2 := by
  unfold expoO; split_ifs <;> simp_all

private lemma gcdO_mul_denO (a e : F) :
    gcdO n a e * denO n a e = (X ^ Fintype.card F - X) ^ 2 := by
  rw [X_pow_card_sub_X_eq_prod, ← Finset.prod_pow, gcdO, denO, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ ↦ by rw [← pow_add, Nat.sub_add_cancel (expoO_le_two a e c)]

private lemma gcdO_ne_zero (a e : F) : gcdO n a e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ ↦ pow_ne_zero _ (X_sub_C_ne_zero c)

private lemma denO_ne_zero (a e : F) : denO n a e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun c _ ↦ pow_ne_zero _ (X_sub_C_ne_zero c)

private lemma natDegree_denO (a e : F) : (denO n a e).natDegree = ∑ c, expoO n a e c := by
  rw [denO, natDegree_prod_of_monic _ _ fun c _ ↦ (monic_X_sub_C c).pow _]
  simp

/-- `∑_c expo(c) = 1 + 2 m`, where `m` counts the `c ≠ 0` with `tr(f(c)/c²) = 0`. -/
private lemma sum_expoO (a e : F) :
    ∑ c, expoO n a e c = 1 + 2 * Nat.card {c : F // c ≠ 0 ∧ trO n a e c = 0} := by
  simp only [expoO, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, mul_comm]

/-- `G` divides `numO`: `T` divides it, and `(T - c)²` does where `tr = 1`. -/
private lemma gcdO_dvd_numO (a e : F) (hq : Fintype.card F = 2 ^ n) :
    gcdO n a e ∣ numO a e n := by
  refine Finset.prod_dvd_of_coprime
    (fun x _ y _ hxy ↦ (pairwise_coprime_X_sub_C (K := F) (s := id) Function.injective_id hxy).pow)
    fun c _ ↦ ?_
  by_cases hc : c = 0
  · subst hc
    simp only [expoO, if_true, ne_eq, not_true_eq_false, false_and, if_false, add_zero,
      Nat.reduceSub, pow_one, map_zero, sub_zero]
    exact dvd_mul_right X _
  rcases trace_eq_zero_or_one hq (c⁻¹ ^ 2 * (cubic e a).eval c) with h0 | h1
  · have : expoO n a e c = 2 := by rw [expoO, if_neg hc, if_pos ⟨hc, h0⟩]
    rw [this, Nat.sub_self, pow_zero]
    exact one_dvd _
  · have hne : trO n a e c ≠ 0 := by rw [trO, h1]; exact one_ne_zero
    have : expoO n a e c = 0 := by simp [expoO, hc, hne]
    rw [this, Nat.sub_zero]
    have hY : X - C c ∣ hSeq e a n + X := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_add, eval_X, eval_hSeq_card a e hq hc, h1, mul_one,
        CharTwo.add_self_eq_zero]
    have hQ := X_sub_C_dvd_X_pow_card_sub_X c
    have hGL : (X - C c) ^ 2 ∣ numGL a e n := by
      unfold numGL
      refine dvd_sub (dvd_sub (dvd_add ?_ ?_) ?_) ?_
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hY 2) _
      · rw [mul_assoc, pow_two]
        exact dvd_mul_of_dvd_right (mul_dvd_mul hY hQ) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hQ 2) _
    rw [numGL_eq a e hq] at hGL
    have hcop : IsCoprime ((X - C c) ^ 2) ((X : F[X]) ^ 2) := by
      refine IsCoprime.pow ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun h ↦ hc ?_)
      have := eval_dvd (x := c) h
      simpa [eval_X] using this
    exact hcop.dvd_of_dvd_mul_left hGL

/-- If `numO = G M`, then `M` and the reduced denominator are coprime. -/
private lemma isCoprime_denO (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) {M : F[X]}
    (hM : numO a e n = gcdO n a e * M) : IsCoprime M (denO n a e) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := Fintype.one_lt_card (α := F); rw [hq] at this; simp at this
    · exact h
  refine IsCoprime.prod_right fun c _ ↦ ?_
  by_cases hc : c = 0
  · subst hc
    have : expoO n a e 0 = 1 := by simp [expoO]
    rw [this, pow_one, map_zero, sub_zero]
    refine ((irreducible_X (R := F)).coprime_iff_not_dvd.2 fun hX ↦ ?_).symm
    -- `T² ∣ numO` would force `h(0) = 0`
    have hG : (X : F[X]) ∣ gcdO n a e := by
      have h1 : (X - C (0 : F)) ^ (2 - expoO n a e 0) = X := by rw [this]; simp
      exact h1 ▸ Finset.dvd_prod_of_mem (fun c ↦ (X - C c) ^ (2 - expoO n a e c))
        (Finset.mem_univ 0)
    have h2 : X * X ∣ numO a e n := hM ▸ mul_dvd_mul hG hX
    rw [numO, mul_dvd_mul_iff_left X_ne_zero, X_dvd_iff, coeff_zero_eq_eval_zero] at h2
    have hq0 : Fintype.card F ≠ 0 := Fintype.card_ne_zero
    simp only [eval_add, eval_mul, eval_pow, eval_X, zero_pow hq0, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at h2
    exact eval_hSeq_zero_ne a he hn h2
  by_cases h0 : trO n a e c = 0
  · have : expoO n a e c = 2 := by simp [expoO, hc, h0]
    rw [this]
    refine IsCoprime.pow_right ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 fun hdvd ↦ ?_).symm
    have hN : X - C c ∣ numO a e n := hM ▸ dvd_mul_of_dvd_right hdvd _
    rw [dvd_iff_isRoot, IsRoot.def, eval_numO, eval_hSeq_card a e hq hc] at hN
    rw [trO] at h0
    rw [h0, mul_zero, add_zero] at hN
    exact mul_self_ne_zero.2 hc hN
  · have : expoO n a e c = 0 := by simp [expoO, hc, h0]
    rw [this, pow_zero]
    exact isCoprime_one_right

open scoped Classical in
/-- Manin's value `d (P₀ - Q) = 1 + ∑_c expo(c)`. -/
theorem d_P₀_sub_Q (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    d (P₀ a he hq - Q he) = ∑ c, expoO n a e c + 1 := by
  obtain ⟨M, hM⟩ := gcdO_dvd_numO a e hq
  have hN0 : numO a e n ≠ 0 :=
    ne_zero_of_natDegree_gt (n := 0) (by rw [natDegree_numO a e hq]; omega)
  have hM0 : M ≠ 0 := fun h ↦ hN0 (by rwa [h, mul_zero] at hM)
  have hGι : algebraMap F[X] (RatFunc F) (gcdO n a e) ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective _)).2 (gcdO_ne_zero a e)
  have hx : algebraMap F[X] (RatFunc F) (numO a e n) /
      algebraMap F[X] (RatFunc F) ((X ^ Fintype.card F - X) ^ 2) =
      algebraMap F[X] (RatFunc F) M / algebraMap F[X] (RatFunc F) (denO n a e) := by
    rw [hM, ← gcdO_mul_denO, map_mul, map_mul, mul_div_mul_left _ _ hGι]
  obtain ⟨h1, h2⟩ := natDegree_num_denom_of_eq_div hM0 (denO_ne_zero a e)
    (isCoprime_denO a he hq hM) hx
  rw [x_P₀_sub_Q a he hq, h1, h2]
  have hdegN := natDegree_numO a e hq
  rw [hM, natDegree_mul (gcdO_ne_zero a e) hM0] at hdegN
  have hdegQ := congrArg natDegree (gcdO_mul_denO (n := n) a e)
  rw [natDegree_mul (gcdO_ne_zero a e) (denO_ne_zero a e), natDegree_pow,
    natDegree_X_pow_sub_X Fintype.one_lt_card] at hdegQ
  have hden := natDegree_denO (n := n) a e
  rw [max_eq_left (by omega)]
  omega

/-! ### The point count -/

omit [DecidableEq F] in
/-- In characteristic two every element has exactly one square root. -/
private lemma natCard_sqrt (v : F) : Nat.card {y : F // y ^ 2 = v} = 1 := by
  have hinj : Function.Injective fun y : F ↦ y ^ 2 := frobenius_inj F 2
  have hsurj := Finite.injective_iff_surjective.1 hinj
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun y z ↦ Subtype.ext (hinj (y.2.trans z.2.symm))⟩, ?_⟩
  obtain ⟨y, hy⟩ := hsurj v
  exact ⟨⟨y, hy⟩⟩

/-- **Point count** for `Y² + X Y = X³ + a X² + e`: `1 + ∑_c expo(c)` points. -/
theorem natCard_point_curve (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) :
    Nat.card (curve a e).toAffine.Point = 1 + ∑ c, expoO n a e c := by
  rw [(curve a e).toAffine.natCard_point_eq_one_add_equation (by rw [curve_Δ]; exact he)]
  congr 1
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun x y ↦
    (curve a e).toAffine.Equation x y), Nat.card_sigma]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have heq (y : F) : (curve a e).toAffine.Equation c y ↔ y ^ 2 + c * y = (cubic e a).eval c := by
    rw [Affine.equation_iff]
    simp only [curve, cubic, eval_add, eval_mul, eval_pow, eval_X, eval_C]
    constructor <;> intro h <;> linear_combination h
  rw [Nat.card_congr (Equiv.subtypeEquivRight heq)]
  by_cases hc : c = 0
  · subst hc
    have : expoO n a e 0 = 1 := by simp [expoO]
    rw [this]
    simp only [zero_mul, add_zero]
    have h0 : (cubic e a).eval 0 = e := by simp [cubic]
    rw [h0]
    exact natCard_sqrt e
  · rw [natCard_sq_add_mul_eq hc hq]
    by_cases h0 : trO n a e c = 0
    · rw [trO] at h0
      simp [expoO, hc, trO, h0]
    · rw [trO] at h0
      simp [expoO, hc, trO, h0]

/-! ### Hasse's bound for `Y² + X Y = X³ + a X² + e` -/

/-- An odd divisor of a power of two is `± 1`. -/
private lemma eq_one_or_neg_one_of_odd_dvd {o : ℤ} {m : ℕ} (ho : Odd o) (hd : o ∣ 2 ^ m) :
    o = 1 ∨ o = -1 := by
  have h1 : o.natAbs ∣ 2 ^ m := by
    have := Int.natAbs_dvd_natAbs.2 hd
    simpa [Int.natAbs_pow] using this
  have h2 : Nat.Coprime o.natAbs (2 ^ m) :=
    Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 (Int.natAbs_odd.2 ho))
  have := Nat.Coprime.eq_one_of_dvd h2 h1
  omega

/-- `k (k + 1) = 2 ^ m` forces `2 ^ m ≤ 2`. -/
private lemma two_pow_le_two_of_eq {k : ℤ} {m : ℕ} (h : k * (k + 1) = 2 ^ m) :
    (2 : ℤ) ^ m ≤ 2 := by
  rcases Int.even_or_odd k with hk | hk
  · have hd : k + 1 ∣ 2 ^ m := ⟨k, by rw [← h]; ring⟩
    rcases eq_one_or_neg_one_of_odd_dvd hk.add_one hd with h1 | h1
    · have : k = 0 := by omega
      subst this; rw [← h]; norm_num
    · have : k = -2 := by omega
      subst this; rw [← h]; norm_num
  · have hd : k ∣ 2 ^ m := ⟨k + 1, h.symm⟩
    rcases eq_one_or_neg_one_of_odd_dvd hk hd with h1 | h1
    · subst h1; rw [← h]; norm_num
    · subst h1; rw [← h]; norm_num

/-- A nonnegative integer quadratic `m² + S m + q` with `S` odd, `q = 2 ^ m₀` and `|S| < q` has
`S² ≤ 4 q`. -/
private lemma sq_le_of_forall_nonneg {S q : ℤ} {m₀ : ℕ} (hq : q = 2 ^ m₀) (hS : Odd S)
    (hSq : |S| ≤ q - 1) (h : ∀ m : ℤ, 0 ≤ m ^ 2 + S * m + q) : S ^ 2 ≤ 4 * q := by
  subst hq
  obtain ⟨k, rfl⟩ := hS
  have hk := h (-(k + 1))
  have hle : k * (k + 1) ≤ 2 ^ m₀ := by nlinarith
  rcases hle.lt_or_eq with hlt | heq
  · nlinarith
  · have h2 := two_pow_le_two_of_eq heq
    have habs : |2 * k + 1| ≤ 1 := by linarith
    have : (2 * k + 1) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (2 * k + 1)]
    have h1 : (1 : ℤ) ≤ 2 ^ m₀ := one_le_pow₀ (by norm_num)
    linarith

/-- Two functions `ℤ → ℤ` with `f (m + 1) + f (m - 1) = 2 f m + 2` that agree at `0` and `1`
agree everywhere. -/
private lemma eq_of_rec {f g : ℤ → ℤ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hf : ∀ m, f (m + 1) + f (m - 1) = 2 * f m + 2)
    (hg : ∀ m, g (m + 1) + g (m - 1) = 2 * g m + 2) (n : ℤ) : f n = g n := by
  suffices h : f n = g n ∧ f (n + 1) = g (n + 1) from h.1
  induction n using Int.induction_on with
  | zero => exact ⟨h0, by rwa [zero_add]⟩
  | succ i ih =>
    have a := hf ((i : ℤ) + 1)
    have b := hg ((i : ℤ) + 1)
    rw [add_sub_cancel_right] at a b
    exact ⟨ih.2, by omega⟩
  | pred i ih =>
    rw [sub_add_cancel]
    exact ⟨by linarith [hf (-(i : ℤ)), hg (-(i : ℤ)), ih.1], ih.1⟩

open scoped Classical in
/-- Manin's closed form: `d (P₀ - m • Q) = m² + S m + q` with `S = ∑_c expo(c) - q`. -/
theorem d_P₀_sub_zsmul_Q (a : F) (he : e ≠ 0) (hq : Fintype.card F = 2 ^ n) (m : ℤ) :
    (d (P₀ a he hq - m • Q he) : ℤ) =
      m ^ 2 + ((∑ c, expoO n a e c : ℕ) - Fintype.card F : ℤ) * m + Fintype.card F := by
  refine eq_of_rec (f := fun m ↦ (d (P₀ a he hq - m • Q he) : ℤ))
    (g := fun m ↦ m ^ 2 + ((∑ c, expoO n a e c : ℕ) - Fintype.card F : ℤ) * m +
      Fintype.card F)
    (by simp only [zero_zsmul, sub_zero, d_P₀ a he hq]; ring)
    (by simp only [one_zsmul, d_P₀_sub_Q a he hq]; push_cast; ring)
    (fun m ↦ ?_) (fun _ ↦ by ring) m
  have h := parallelogram he (P₀ a he hq - m • Q he) (Q he)
  have e1 : P₀ a he hq - m • Q he + Q he = P₀ a he hq - (m - 1) • Q he := by
    rw [sub_zsmul, one_zsmul]; abel
  have e2 : P₀ a he hq - m • Q he - Q he = P₀ a he hq - (m + 1) • Q he := by
    rw [add_zsmul, one_zsmul]; abel
  rw [d_Q he, e1, e2] at h
  omega

omit [DecidableEq F] in
/-- **Hasse's bound** for `Y² + X Y = X³ + a X² + e` over a finite field of characteristic two:
`(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_curve (a : F) (he : e ≠ 0) :
    ((Nat.card (curve a e).toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤
      4 * Fintype.card F := by
  classical
  obtain ⟨n, -, hq⟩ := FiniteField.card F 2
  have hcount := natCard_point_curve a he hq
  have hkey := d_P₀_sub_zsmul_Q a he hq
  have hsum := sum_expoO (n := n) a e
  -- `m < q`: the count excludes `c = 0`
  have hm : Nat.card {c : F // c ≠ 0 ∧ trO n a e c = 0} < Fintype.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype_lt (x := 0) (by simp)
  generalize Nat.card {c : F // c ≠ 0 ∧ trO n a e c = 0} = N at hsum hm
  rw [hsum] at hcount hkey
  push_cast at hkey
  have hn : 1 ≤ (n : ℕ) := n.pos
  have hqz : (Fintype.card F : ℤ) = 2 ^ (n : ℕ) := by rw [hq]; push_cast; rfl
  have hq2 : (Fintype.card F : ℤ) = 2 * 2 ^ ((n : ℕ) - 1) := by
    rw [hqz, ← pow_succ']; congr 1; omega
  have hmz : (N : ℤ) < Fintype.card F := by exact_mod_cast hm
  have hodd : Odd (1 + 2 * (N : ℤ) - Fintype.card F) := by
    rw [Int.odd_iff]; omega
  have hSq : |1 + 2 * (N : ℤ) - Fintype.card F| ≤ Fintype.card F - 1 := by
    rw [abs_le]; constructor <;> omega
  have hpos : ∀ m : ℤ, 0 ≤ m ^ 2 + (1 + 2 * (N : ℤ) - Fintype.card F) * m + Fintype.card F :=
    fun m ↦ (hkey m) ▸ Nat.cast_nonneg _
  have hbound := sq_le_of_forall_nonneg hqz hodd hSq hpos
  rw [hcount]
  push_cast
  linarith [hbound, show (1 + (1 + 2 * (N : ℤ)) - (Fintype.card F + 1)) ^ 2 =
    (1 + 2 * (N : ℤ) - Fintype.card F) ^ 2 by ring]

end Frobenius

end WeierstrassCurve.Manin.CharTwo.Ordinary

namespace WeierstrassCurve

open Manin.CharTwo

section CharTwo

variable {F : Type*} [Field F] [Fintype F] [CharP F 2]

/-- A curve in the normal form `a₁ = 1`, `a₃ = a₄ = 0` is `Y² + X Y = X³ + a₂ X² + a₆`. -/
private lemma eq_curve_of_isCharTwoJNeZeroNF (W : WeierstrassCurve F) [W.IsCharTwoJNeZeroNF] :
    W = Ordinary.curve W.a₂ W.a₆ := by
  ext <;> simp [Ordinary.curve, a₁_of_isCharTwoJNeZeroNF, a₃_of_isCharTwoJNeZeroNF,
    a₄_of_isCharTwoJNeZeroNF]

/-- **Hasse's bound** for a curve in the characteristic-two normal form with `j ≠ 0`. -/
theorem hasse_bound_of_isCharTwoJNeZeroNF (W : WeierstrassCurve F) [W.IsElliptic]
    [W.IsCharTwoJNeZeroNF] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  have he : W.a₆ ≠ 0 := by
    have h := W.isUnit_Δ.ne_zero
    rwa [Δ_of_isCharTwoJNeZeroNF_of_char_two] at h
  rw [eq_curve_of_isCharTwoJNeZeroNF W]
  exact Ordinary.hasse_bound_curve _ he

/-- **Hasse's bound in characteristic two**: an elliptic curve over a finite field of
characteristic two with `q` elements has `(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_of_charTwo (W : WeierstrassCurve F) [W.IsElliptic] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  classical
  obtain ⟨C, hC⟩ := W.exists_variableChange_isCharTwoNF
  have hcard : Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point :=
    Nat.card_congr (variableChangePointEquiv C W).toEquiv
  rw [← hcard]
  rcases hC with _ | _
  · exact hasse_bound_of_isCharTwoJNeZeroNF (C • W)
  · exact hasse_bound_of_isCharTwoJEqZeroNF (C • W)

end CharTwo

/-- **Hasse's bound** for every finite field: an elliptic curve over a finite field with `q`
elements has `(#E(F) - (q + 1))² ≤ 4 q`. -/
theorem hasse_bound_of_finite {F : Type*} [Field F] [Fintype F] (W : WeierstrassCurve F)
    [W.IsElliptic] :
    ((Nat.card W.toAffine.Point : ℤ) - (Fintype.card F + 1)) ^ 2 ≤ 4 * Fintype.card F := by
  by_cases h : ringChar F = 2
  · haveI : CharP F 2 := ringChar.of_eq h
    exact hasse_bound_of_charTwo W
  · exact hasse_bound h W

/-- **Hasse's theorem**, real form, over every finite field:
`|q + 1 - #E(F)| ≤ 2 √q`. -/
theorem abs_card_add_one_sub_natCard_point_le {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) [W.IsElliptic] :
    |(Nat.card F : ℝ) + 1 - (Nat.card W.toAffine.Point : ℝ)| ≤ 2 * Real.sqrt (Nat.card F) := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  have h : ((Fintype.card F : ℝ) + 1 - Nat.card W.toAffine.Point) ^ 2 ≤ 4 * Fintype.card F := by
    have h' : ((Nat.card W.toAffine.Point : ℝ) - (Fintype.card F + 1)) ^ 2 ≤
        4 * Fintype.card F := mod_cast hasse_bound_of_finite W
    nlinarith [h']
  calc |(Fintype.card F : ℝ) + 1 - Nat.card W.toAffine.Point|
      ≤ Real.sqrt (4 * Fintype.card F) := Real.abs_le_sqrt h
    _ = 2 * Real.sqrt (Fintype.card F) := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq (by norm_num)]

end WeierstrassCurve

end
end

-- ===== The step =====

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  fun _ _ _ W _ ↦ WeierstrassCurve.abs_card_add_one_sub_natCard_point_le W
