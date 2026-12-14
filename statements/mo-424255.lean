import Mathlib.Algebra.Field.Defs

/-!
# Singular Del Pezzo surfaces of degree 2 and projection from a singular point (mo-424255)

Over a field `k` of characteristic different from `2`, a (normal/Gorenstein) singular Del Pezzo
surface `X` of degree `2` is given in weighted projective space `P(1, 1, 1, 2)` with coordinates
`[x : y : z : w]` by a weighted quartic equation `w^2 = F(x, y, z)`, where `F` is a homogeneous
quartic in `x, y, z`.

This file formalizes the projection from a singular point `P = [0 : 0 : 1 : 0]` of `X`:
1. The singular vertex `[0 : 0 : 0 : 1]` of `P(1, 1, 1, 2)` never lies on `X`. Since `2 ≠ 0` in
   `k`, every singular point of `X` has `w = 0` and lies over a singular point of the branch
   quartic `F = 0`. Moreover, `P = [0 : 0 : 1 : 0]` is singular on `X` if and only if the
   coefficients of `z^4`, `x z^3`, and `y z^3` in `F` vanish, giving the decomposition
   `F(x, y, z) = z^2 q_2(x, y) + z c_3(x, y) + f_4(x, y)`.
2. Projection from `P` in `P(1, 1, 1, 2)`, given by `[x : y : z : w] ↦ [x : y : w]`, composes
   with the Veronese embedding `[x : y : w] ↦ [x^2 : x y : y^2 : w]` to define a regular map
   `X \ {P} → Q \ {[0 : 0 : 0 : 1]}`, where `Q = {u_0 u_2 = u_1^2} ⊂ P^3` is the singular
   quadric cone (isomorphic to `P(1, 1, 2)`).
3. Complete trichotomy for the image and fibers of the projection depending on the multiplicity of
   the branch quartic `F = 0` at `[0 : 0 : 1]`:
   - Double point (`q_2 ≠ 0`): the projection is a degree-2 cover of the quadric cone `Q` on the
     locus `q_2 ≠ 0`, with an explicit covering involution and quadratic discriminant
     `Δ = c_3^2 - 4 q_2 (f_4 - w^2)`.
   - Triple point (`q_2 = 0`, `c_3 ≠ 0`): the projection is a birational isomorphism onto the
     quadric cone `Q ⊂ P^3`, with explicit rational inverse on the open locus `c_3 ≠ 0`.
   - Quadruple point / cone (`q_2 = 0`, `c_3 = 0`): `X` is a cone with vertex `P`, the projection
     is not dominant onto `Q`, and its exact image in `P^3` is the complete intersection of two
     quadrics `{u_0 u_2 = u_1^2, u_3^2 = Q_{f_4}(u_0, u_1, u_2)}` (an arithmetic genus-1 curve)
     with affine-line fibers.
-/

namespace OMA.S_mo_424255

/-- Binary quadratic form `q_2(x, y)` extracted from coefficients `3, 4, 5` of `F`. -/
def evalQ2 {k : Type} [Field k] (F : Fin 15 → k) (x y : k) : k :=
  F 3 * x ^ 2 + F 4 * x * y + F 5 * y ^ 2

/-- Binary cubic form `c_3(x, y)` extracted from coefficients `6, 7, 8, 9` of `F`. -/
def evalC3 {k : Type} [Field k] (F : Fin 15 → k) (x y : k) : k :=
  F 6 * x ^ 3 + F 7 * x ^ 2 * y + F 8 * x * y ^ 2 + F 9 * y ^ 3

/-- Binary quartic form `f_4(x, y)` extracted from coefficients `10, 11, 12, 13, 14` of `F`. -/
def evalF4 {k : Type} [Field k] (F : Fin 15 → k) (x y : k) : k :=
  F 10 * x ^ 4 + F 11 * x ^ 3 * y + F 12 * x ^ 2 * y ^ 2 + F 13 * x * y ^ 3 + F 14 * y ^ 4

/-- Evaluation of a general homogeneous quartic `F(x, y, z)` in three variables. -/
def evalQuartic {k : Type} [Field k] (F : Fin 15 → k) (x y z : k) : k :=
  F 0 * z ^ 4 + F 1 * x * z ^ 3 + F 2 * y * z ^ 3 +
    evalQ2 F x y * z ^ 2 + evalC3 F x y * z + evalF4 F x y

/-- Formal partial derivative `∂F/∂x`. -/
def dQuarticDx {k : Type} [Field k] (F : Fin 15 → k) (x y z : k) : k :=
  F 1 * z ^ 3 + (2 * F 3 * x + F 4 * y) * z ^ 2 +
    (3 * F 6 * x ^ 2 + 2 * F 7 * x * y + F 8 * y ^ 2) * z +
    (4 * F 10 * x ^ 3 + 3 * F 11 * x ^ 2 * y + 2 * F 12 * x * y ^ 2 + F 13 * y ^ 3)

/-- Formal partial derivative `∂F/∂y`. -/
def dQuarticDy {k : Type} [Field k] (F : Fin 15 → k) (x y z : k) : k :=
  F 2 * z ^ 3 + (F 4 * x + 2 * F 5 * y) * z ^ 2 +
    (F 7 * x ^ 2 + 2 * F 8 * x * y + 3 * F 9 * y ^ 2) * z +
    (F 11 * x ^ 3 + 2 * F 12 * x ^ 2 * y + 3 * F 13 * x * y ^ 2 + 4 * F 14 * y ^ 3)

/-- Formal partial derivative `∂F/∂z`. -/
def dQuarticDz {k : Type} [Field k] (F : Fin 15 → k) (x y z : k) : k :=
  4 * F 0 * z ^ 3 + 3 * F 1 * x * z ^ 2 + 3 * F 2 * y * z ^ 2 +
    2 * evalQ2 F x y * z + evalC3 F x y

/-- The quadratic form on `P^3` corresponding to `f_4(x, y)` under the Veronese map
`(u_0, u_1, u_2) = (x^2, x y, y^2)`. -/
def quadricF4 {k : Type} [Field k] (F : Fin 15 → k) (u₀ u₁ u₂ : k) : k :=
  F 10 * u₀ ^ 2 + F 11 * u₀ * u₁ + F 12 * u₀ * u₂ + F 13 * u₁ * u₂ + F 14 * u₂ ^ 2

/-- Membership of a nonzero representative `(x, y, z, w)` in the degree-2 Del Pezzo surface
`X_F = {w^2 = F(x, y, z)} ⊂ P(1, 1, 1, 2)`. -/
def onDelPezzo2 {k : Type} [Field k] (F : Fin 15 → k) (x y z w : k) : Prop :=
  (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧ w ^ 2 = evalQuartic F x y z

/-- Jacobian singularity condition on `X_F = {w^2 - F(x, y, z) = 0} ⊂ P(1, 1, 1, 2)`. -/
def isSingularDP2 {k : Type} [Field k] (F : Fin 15 → k) (x y z w : k) : Prop :=
  onDelPezzo2 F x y z w ∧ 2 * w = 0 ∧
    dQuarticDx F x y z = 0 ∧ dQuarticDy F x y z = 0 ∧ dQuarticDz F x y z = 0

/-- Weighted projective equivalence in `P(1, 1, 1, 2)`. -/
def equivP1112 {k : Type} [Field k] (p q : k × k × k × k) : Prop :=
  ∃ t : k, t ≠ 0 ∧
    q.1 = t * p.1 ∧ q.2.1 = t * p.2.1 ∧ q.2.2.1 = t * p.2.2.1 ∧ q.2.2.2 = t ^ 2 * p.2.2.2

/-- Weighted projective equivalence in `P(1, 1, 2)`. -/
def equivP112 {k : Type} [Field k] (p q : k × k × k) : Prop :=
  ∃ t : k, t ≠ 0 ∧
    q.1 = t * p.1 ∧ q.2.1 = t * p.2.1 ∧ q.2.2 = t ^ 2 * p.2.2

/-- Ordinary projective equivalence in `P^3`. -/
def equivP3 {k : Type} [Field k] (u v : k × k × k × k) : Prop :=
  ∃ t : k, t ≠ 0 ∧
    v.1 = t * u.1 ∧ v.2.1 = t * u.2.1 ∧ v.2.2.1 = t * u.2.2.1 ∧ v.2.2.2 = t * u.2.2.2

/-- Veronese embedding `P(1, 1, 2) → P^3`, `[x : y : w] ↦ [x^2 : x y : y^2 : w]`. -/
def veronese {k : Type} [Field k] (x y w : k) : k × k × k × k :=
  (x ^ 2, x * y, y ^ 2, w)

/-- Membership in the singular quadric cone `Q = {u_0 u_2 = u_1^2} ⊂ P^3`. -/
def onQuadricCone {k : Type} [Field k] (u₀ u₁ u₂ u₃ : k) : Prop :=
  (u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ u₃ ≠ 0) ∧ u₀ * u₂ = u₁ ^ 2

/-- Discriminant of the quadratic equation `q_2 z^2 + c_3 z + (f_4 - w^2) = 0` in `z`. -/
def discrimDP2 {k : Type} [Field k] (F : Fin 15 → k) (x y w : k) : k :=
  evalC3 F x y ^ 2 - 4 * evalQ2 F x y * (evalF4 F x y - w ^ 2)

/-- Explicit rational inverse of the projection from `P` in the triple-point case `q_2 = 0`. -/
def tripleInverse {k : Type} [Field k] (F : Fin 15 → k) (x y w : k) : k × k × k × k :=
  (x * evalC3 F x y, y * evalC3 F x y, w ^ 2 - evalF4 F x y, w * evalC3 F x y ^ 2)

theorem main :
    ∀ (k : Type) [Field k], (2 : k) ≠ 0 → ∀ (F : Fin 15 → k),
      (¬ onDelPezzo2 F 0 0 0 1) ∧
      (∀ x y z w : k, isSingularDP2 F x y z w →
        w = 0 ∧ evalQuartic F x y z = 0 ∧
          dQuarticDx F x y z = 0 ∧ dQuarticDy F x y z = 0 ∧ dQuarticDz F x y z = 0) ∧
      (isSingularDP2 F 0 0 1 0 ↔ F 0 = 0 ∧ F 1 = 0 ∧ F 2 = 0) ∧
      (isSingularDP2 F 0 0 1 0 →
        (∀ x y z w : k, onDelPezzo2 F x y z w → ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w) →
          (x ≠ 0 ∨ y ≠ 0) ∧ onQuadricCone (x ^ 2) (x * y) (y ^ 2) w) ∧
        (∀ p q : k × k × k × k, equivP1112 p q →
          equivP3 (veronese p.1 p.2.1 p.2.2.2) (veronese q.1 q.2.1 q.2.2.2)) ∧
        (∀ u₀ u₁ u₂ u₃ : k, onQuadricCone u₀ u₁ u₂ u₃ → (u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0) →
          ∃ x y w : k, (x ≠ 0 ∨ y ≠ 0) ∧ equivP3 (veronese x y w) (u₀, u₁, u₂, u₃)) ∧
        (∀ x₁ y₁ w₁ x₂ y₂ w₂ : k, (x₁ ≠ 0 ∨ y₁ ≠ 0) →
          (equivP3 (veronese x₁ y₁ w₁) (veronese x₂ y₂ w₂) ↔
            equivP112 (x₁, y₁, w₁) (x₂, y₂, w₂))) ∧
        (∀ x y w : k, evalQ2 F x y ≠ 0 →
          (∀ z : k, onDelPezzo2 F x y z w ↔
            (2 * evalQ2 F x y * z + evalC3 F x y) ^ 2 = discrimDP2 F x y w) ∧
          (∀ z : k, onDelPezzo2 F x y z w →
            onDelPezzo2 F x y (-z - evalC3 F x y / evalQ2 F x y) w) ∧
          (∀ z₁ z₂ : k, onDelPezzo2 F x y z₁ w → onDelPezzo2 F x y z₂ w →
            z₂ = z₁ ∨ z₂ = -z₁ - evalC3 F x y / evalQ2 F x y) ∧
          (∀ d : k, d ^ 2 = discrimDP2 F x y w →
            ∃ z : k, onDelPezzo2 F x y z w ∧
              2 * evalQ2 F x y * z + evalC3 F x y = d)) ∧
        ((F 3 = 0 ∧ F 4 = 0 ∧ F 5 = 0) →
          ∀ x y w : k, evalC3 F x y ≠ 0 →
            let p := tripleInverse F x y w
            onDelPezzo2 F p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
            ¬ equivP1112 (0, 0, 1, 0) p ∧
            equivP3 (veronese p.1 p.2.1 p.2.2.2) (veronese x y w) ∧
            (∀ z : k, onDelPezzo2 F x y z w → equivP1112 (x, y, z, w) p)) ∧
        ((F 3 = 0 ∧ F 4 = 0 ∧ F 5 = 0 ∧ F 6 = 0 ∧ F 7 = 0 ∧ F 8 = 0 ∧ F 9 = 0) →
          (∀ u₀ u₁ u₂ u₃ : k,
            (∃ x y z w : k, onDelPezzo2 F x y z w ∧
              ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w) ∧
              equivP3 (veronese x y w) (u₀, u₁, u₂, u₃)) ↔
            (onQuadricCone u₀ u₁ u₂ u₃ ∧ u₃ ^ 2 = quadricF4 F u₀ u₁ u₂)) ∧
          (∀ x y w : k, (x ≠ 0 ∨ y ≠ 0) → w ^ 2 = evalF4 F x y →
            ∀ z : k, onDelPezzo2 F x y z w ∧ ¬ equivP1112 (0, 0, 1, 0) (x, y, z, w)))) := by
  sorry

end OMA.S_mo_424255
