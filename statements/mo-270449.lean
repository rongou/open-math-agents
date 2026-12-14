import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Curvature on associated vector bundles
Source: https://mathoverflow.net/questions/270449
Credit: @yhay81

Given a principal `G`-bundle `P → B` with a `G`-invariant Riemannian metric
and a fiber `F` (e.g., a Euclidean vector space `ℝ^k` with an `O(k)`-action),
the associated bundle `M = P ×_G F` inherits a Riemannian metric via the
Riemannian submersion `π̄ : P × F → M`.

At a point `(p, v) ∈ P × F`, the tangent space splits orthogonally as
`TP × TF` with product inner product `g((X_P, X_F), (Y_P, Y_F)) =
⟨X_P, Y_P⟩_P + ⟨X_F, Y_F⟩_F` and product curvature tensor
`R_{P×F}((X_P, X_F), (Y_P, Y_F)) = R_P(X_P, Y_P) + R_F(X_F, Y_F)`.
We define the sectional curvature `secCurv` from the inner product and curvature
tensor, and the O'Neill horizontal sectional curvature of `M` via
`K_M = K_{P×F} + (3 / 4) * ‖[X, Y]^V‖^2 / area(X, Y)`.

We prove for any orthonormal horizontal vectors `X = (X_P, X_F)` and
`Y = (Y_P, Y_F)` in `TP × TF`:
1. The projected parallelogram squared areas `areaP` and `areaF` satisfy
   `0 ≤ areaP ≤ 1` and `0 ≤ areaF ≤ 1`.
2. When `areaP ≠ 0` and `areaF ≠ 0`,
   `K_M = areaP * K_P + areaF * K_F + (3 / 4) * ‖vBracket‖^2`.
3. When the fiber `F` is flat (`R_F = 0`, as for an associated vector bundle
   with flat Euclidean fiber) and `areaP ≠ 0`,
   `K_M = areaP * K_P + (3 / 4) * ‖vBracket‖^2 ≥ areaP * K_P`.
4. For purely `P`-horizontal planes (`X_F = 0` and `Y_F = 0`), `areaP = 1`,
   `K_M = K_P + (3 / 4) * ‖vBracket‖^2 ≥ K_P`, with strict increase `K_M > K_P`
   if and only if the vertical bracket `vBracket = [X, Y]^V` is nonzero.
-/

namespace OMA.S_mo_270449

/-- Squared area `‖x‖² ‖y‖² - ⟨x, y⟩²` of the parallelogram spanned by `x` and `y`. -/
noncomputable def areaSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ℝ :=
  inner ℝ x x * inner ℝ y y - (inner ℝ x y) ^ 2

/-- Sectional curvature `R(x, y) / areaSq(x, y)` from a curvature functional `R`. -/
noncomputable def secCurv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → E → ℝ) (x y : E) : ℝ :=
  R x y / areaSq x y

/-- Product inner product on `TP × TF`. -/
noncomputable def prodInner {TP TF : Type*}
    [NormedAddCommGroup TP] [InnerProductSpace ℝ TP]
    [NormedAddCommGroup TF] [InnerProductSpace ℝ TF]
    (X Y : TP × TF) : ℝ :=
  inner ℝ X.1 Y.1 + inner ℝ X.2 Y.2

/-- Squared area in the product metric on `TP × TF`. -/
noncomputable def prodAreaSq {TP TF : Type*}
    [NormedAddCommGroup TP] [InnerProductSpace ℝ TP]
    [NormedAddCommGroup TF] [InnerProductSpace ℝ TF]
    (X Y : TP × TF) : ℝ :=
  prodInner X X * prodInner Y Y - (prodInner X Y) ^ 2

/-- O'Neill horizontal sectional curvature of the associated bundle `M = P ×_G F`. -/
noncomputable def assocSecCurv {TP TF V : Type*}
    [NormedAddCommGroup TP] [InnerProductSpace ℝ TP]
    [NormedAddCommGroup TF] [InnerProductSpace ℝ TF]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R_P : TP → TP → ℝ) (R_F : TF → TF → ℝ)
    (X Y : TP × TF) (vBracket : V) : ℝ :=
  (R_P X.1 Y.1 + R_F X.2 Y.2 + (3 / 4 : ℝ) * ‖vBracket‖ ^ 2) / prodAreaSq X Y

theorem main :
    ∀ {TP TF V : Type*}
      [NormedAddCommGroup TP] [InnerProductSpace ℝ TP]
      [NormedAddCommGroup TF] [InnerProductSpace ℝ TF]
      [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (R_P : TP → TP → ℝ) (R_F : TF → TF → ℝ)
      (X Y : TP × TF) (vBracket : V),
      prodInner X X = 1 →
      prodInner Y Y = 1 →
      prodInner X Y = 0 →
      (0 ≤ areaSq X.1 Y.1 ∧ areaSq X.1 Y.1 ≤ 1 ∧
       0 ≤ areaSq X.2 Y.2 ∧ areaSq X.2 Y.2 ≤ 1) ∧
      (areaSq X.1 Y.1 ≠ 0 → areaSq X.2 Y.2 ≠ 0 →
        assocSecCurv R_P R_F X Y vBracket =
          areaSq X.1 Y.1 * secCurv R_P X.1 Y.1 +
          areaSq X.2 Y.2 * secCurv R_F X.2 Y.2 +
          (3 / 4 : ℝ) * ‖vBracket‖ ^ 2) ∧
      (R_F X.2 Y.2 = 0 → areaSq X.1 Y.1 ≠ 0 →
        assocSecCurv R_P R_F X Y vBracket =
          areaSq X.1 Y.1 * secCurv R_P X.1 Y.1 + (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 ∧
        areaSq X.1 Y.1 * secCurv R_P X.1 Y.1 ≤ assocSecCurv R_P R_F X Y vBracket) ∧
      (X.2 = 0 → Y.2 = 0 → R_F 0 0 = 0 →
        areaSq X.1 Y.1 = 1 ∧
        assocSecCurv R_P R_F X Y vBracket =
          secCurv R_P X.1 Y.1 + (3 / 4 : ℝ) * ‖vBracket‖ ^ 2 ∧
        secCurv R_P X.1 Y.1 ≤ assocSecCurv R_P R_F X Y vBracket ∧
        (secCurv R_P X.1 Y.1 < assocSecCurv R_P R_F X Y vBracket ↔ vBracket ≠ 0)) := by
  sorry

end OMA.S_mo_270449
