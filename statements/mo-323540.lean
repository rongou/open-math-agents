import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Invariant Polynomials in the Curvature Tensor vs. Characteristic Classes (MO 323540)

Formalizes the algebraic relationship between `O(4)`/`SO(4)`-invariant quadratic
polynomials on the space of 4-dimensional algebraic curvature tensors `AlgCurv4 K`
(type (2)) and Chern-Weil characteristic 4-forms (type (1), spanned by the Euler/Pfaffian
form and the first Pontryagin form):

1. **Chern-Gauss-Bonnet Pfaffian identity**: For every algebraic curvature tensor
   `T : AlgCurv4 K` (over a field `K` with `2 ≠ 0`),
   `eulerForm4 T = 4 * (normCurvSq4 T - 4 * normRicciSq4 T + (scalar4 T)^2)`.
2. **`O(4)` parity dichotomy**: Under the orientation-reversing reflection
   `(x_0, x_1, x_2, x_3) ↦ (-x_0, x_1, x_2, x_3)`, every `T : AlgCurv4 K` admits a
   reflected algebraic curvature tensor `T'` for which `normCurvSq4`, `normRicciSq4`,
   `scalar4`, and `eulerForm4` are invariant, while `pontForm4` reverses sign.
3. **Exact algebraic characterization of the Chern-Weil subspace**: Over any field `K`
   with `2 ≠ 0` and `3 ≠ 0`, a quadratic `SO(4)`-invariant
   `a * |R|^2 + b * |Ric|^2 + c * s^2 + d * pont(T)` agrees with a Chern-Weil combination
   `c_1 * euler(T) + c_2 * pont(T)` on all algebraic curvature tensors if and only if
   `b = -4 * a` and `c = a`.
4. **Strict inclusion (type (2) strictly larger than type (1))**: None of `|R|^2`,
   `|Ric|^2`, or `s^2` lies in the Chern-Weil subspace `span{eulerForm4, pontForm4}`.
-/

namespace OMA.S_mo_323540

open scoped BigOperators

/-- Algebraic curvature tensor in dimension 4 over a commutative ring `K`, satisfying
left/right skew-symmetry, pair symmetry, and the first Bianchi identity. -/
structure AlgCurv4 (K : Type) [CommRing K] where
  R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → K
  skew_left : ∀ i j k l, R j i k l = -R i j k l
  skew_right : ∀ i j k l, R i j l k = -R i j k l
  pair_symm : ∀ i j k l, R k l i j = R i j k l
  bianchi : ∀ i j k l, R i j k l + R i k l j + R i l j k = 0

/-- Four-dimensional Levi-Civita symbol `ε_{ijkl} ∈ {-1, 0, 1}`. -/
def leviCivita4 (i j k l : Fin 4) : ℤ :=
  if i = j ∨ i = k ∨ i = l ∨ j = k ∨ j = l ∨ k = l then 0
  else
    let inv :=
      (if j < i then 1 else 0) + (if k < i then 1 else 0) + (if l < i then 1 else 0) +
      (if k < j then 1 else 0) + (if l < j then 1 else 0) + (if l < k then 1 else 0)
    if inv % 2 = 0 then 1 else -1

/-- Ricci curvature tensor `Ric_{ij} = ∑_k R_{kikj}`. -/
def ricci4 {K : Type} [CommRing K] (T : AlgCurv4 K) (i j : Fin 4) : K :=
  ∑ k : Fin 4, T.R k i k j

/-- Scalar curvature `s = ∑_i Ric_{ii}`. -/
def scalar4 {K : Type} [CommRing K] (T : AlgCurv4 K) : K :=
  ∑ i : Fin 4, ricci4 T i i

/-- Squared norm `|R|^2 = ∑_{i,j,k,l} R_{ijkl}^2` of the curvature tensor. -/
def normCurvSq4 {K : Type} [CommRing K] (T : AlgCurv4 K) : K :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, T.R i j k l * T.R i j k l

/-- Squared norm `|Ric|^2 = ∑_{i,j} Ric_{ij}^2` of the Ricci tensor. -/
def normRicciSq4 {K : Type} [CommRing K] (T : AlgCurv4 K) : K :=
  ∑ i : Fin 4, ∑ j : Fin 4, ricci4 T i j * ricci4 T i j

/-- First Pontryagin 4-form contraction `∑_{i,j,k,l,a,b} ε_{klab} R_{ijkl} R_{ijab}`. -/
def pontForm4 {K : Type} [CommRing K] (T : AlgCurv4 K) : K :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
    (leviCivita4 k l a b : K) * T.R i j k l * T.R i j a b

/-- Euler / Pfaffian 4-form contraction
`∑_{i,j,k,l,a,b,c,d} ε_{ijkl} ε_{abcd} R_{ijab} R_{klcd}`. -/
def eulerForm4 {K : Type} [CommRing K] (T : AlgCurv4 K) : K :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      (leviCivita4 i j k l : K) * (leviCivita4 a b c d : K) * T.R i j a b * T.R k l c d

/-- Sign factor for the orientation-reversing reflection `(x_0, x_1, x_2, x_3) ↦ (-x_0, x_1, x_2, x_3)`. -/
def reflectSign (i : Fin 4) : ℤ :=
  if i = 0 then -1 else 1

/-- Predicate stating that `T'` is the reflection of `T` under `(x_0, x_1, x_2, x_3) ↦ (-x_0, x_1, x_2, x_3)`. -/
def IsReflected4 {K : Type} [CommRing K] (T T' : AlgCurv4 K) : Prop :=
  ∀ i j k l : Fin 4,
    T'.R i j k l =
      (reflectSign i : K) * (reflectSign j : K) * (reflectSign k : K) * (reflectSign l : K) *
        T.R i j k l

/-- Main theorem answering MO 323540 in dimension 4. -/
theorem main :
    -- (1) Chern-Gauss-Bonnet Pfaffian identity on all 4D algebraic curvature tensors
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (T : AlgCurv4 K),
      eulerForm4 T = 4 * (normCurvSq4 T - 4 * normRicciSq4 T + (scalar4 T) ^ 2)) ∧
    -- (2) O(4) parity dichotomy under orientation reversal
    (∀ (K : Type) [CommRing K] (T : AlgCurv4 K),
      ∃ T' : AlgCurv4 K, IsReflected4 T T' ∧
        normCurvSq4 T' = normCurvSq4 T ∧
        normRicciSq4 T' = normRicciSq4 T ∧
        scalar4 T' = scalar4 T ∧
        eulerForm4 T' = eulerForm4 T ∧
        pontForm4 T' = -pontForm4 T) ∧
    -- (3) Exact algebraic characterization of the Chern-Weil subspace in dimension 4
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      ∀ (a b c d : K),
        (∃ c₁ c₂ : K, ∀ T : AlgCurv4 K,
          a * normCurvSq4 T + b * normRicciSq4 T + c * (scalar4 T) ^ 2 + d * pontForm4 T =
            c₁ * eulerForm4 T + c₂ * pontForm4 T) ↔
        (b = -4 * a ∧ c = a)) ∧
    -- (4) Strict containment: |R|^2, |Ric|^2, and s^2 are not Chern-Weil forms
    (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 →
      (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, normCurvSq4 T = c₁ * eulerForm4 T + c₂ * pontForm4 T) ∧
      (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, normRicciSq4 T = c₁ * eulerForm4 T + c₂ * pontForm4 T) ∧
      (¬ ∃ c₁ c₂ : K, ∀ T : AlgCurv4 K, (scalar4 T) ^ 2 = c₁ * eulerForm4 T + c₂ * pontForm4 T)) := by
  sorry

end OMA.S_mo_323540
