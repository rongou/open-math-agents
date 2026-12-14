import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace OMA.S_mo_301030

open Polynomial

/-- A bivariate polynomial `F(X, Y)` viewed in `K[Y][X]` has order at least `r` at the origin
`(0, 0)` when every monomial `X^i Y^j` with `i + j < r` has coefficient zero. -/
def VanishesBelowOrder {K : Type*} [Semiring K] (F : (K[X])[X]) (r : ℕ) : Prop :=
  ∀ i j : ℕ, i + j < r → (F.coeff i).coeff j = 0

/-- The dehomogenized tangent cone `F_r(X, 1) = ∑_{i=0}^r c_{i, r-i} X^i` of `F(X, Y)`
of multiplicity `r` at `(0, 0)`. -/
noncomputable def tangentCone {K : Type*} [Semiring K] (F : (K[X])[X]) (r : ℕ) : K[X] :=
  ∑ i ∈ Finset.range (r + 1), C ((F.coeff i).coeff (r - i)) * X ^ i

/-- The residual polynomial `f~(X) = F(X, 0) / X^r = ∑_{k=0}^{d-r} c_{r+k, 0} X^k` encoding
the remaining intersections of `F(X, Y) = 0` with the line `Y = 0` away from `(0, 0)`. -/
noncomputable def sliceTail {K : Type*} [Semiring K] (F : (K[X])[X]) (d r : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (d - r + 1), C ((F.coeff (r + k)).coeff 0) * X ^ k

/-- Intersection number of two projective plane curves via the resultant and tangent cones
(Kirwan, *Complex Algebraic Curves*, Proposition 3.22 and Remark 3.23; Gibson,
*Elementary Geometry of Plane Curves*, Lemma 14.8).

After moving the intersection point `P` to `[0 : 0 : 1]` and dehomogenizing at `Z = 1`, the
curves are given by `F(X, Y), G(X, Y) ∈ K[Y][X]` of `X`-degrees `d, e` and multiplicities
`r, s` at `(0, 0)`. The intersection multiplicity `I(C, D, P)` is the `Y`-adic valuation of
`Res_X(F, G) ∈ K[Y]`.

1. **Exact Resultant Factorization**: Over any commutative ring `K`,
   `Res_X(F, G) = Y^(r*s) * Q(Y)` where
   `Q(0) = (-1)^(s*(d-r)) * Res(F_r(X, 1), G_s(X, 1)) * Res(f~, g~)`.
2. **Multiplicity Inequality**: `Y^(r*s) ∣ Res_X(F, G)` (i.e., `I(C, D, P) ≥ r * s`).
3. **Equality Criterion**: Under the standard coordinate conditions (a) `[1:0:0] ∉ C ∪ D`,
   (b) no other point of `C ∩ D` lies on `Y = 0`, and (c) `[1:0:0]` lies on no tangent line
   to `C` or `D` at `P`, we have `I(C, D, P) = r * s` (`Y^(r*s+1) ∤ Res_X(F, G)`) if and
   only if `F_r(X, 1)` and `G_s(X, 1)` are coprime (and over an algebraically closed field,
   if and only if `C` and `D` share no common tangent line at `P`).
4. **Transverse Intersection (`I(C, D, P) = 1`)**: For `r, s ≥ 1` under conditions (a)-(c),
   `Y ∣ Res_X(F, G) ∧ ¬ (Y^2 ∣ Res_X(F, G))` if and only if `r = 1`, `s = 1`, and the
   tangent lines `F_1(X, 1)` and `G_1(X, 1)` are distinct (coprime). -/
theorem main :
    (∀ {K : Type*} [CommRing K] (F G : (K[X])[X]) (d e r s : ℕ),
      r ≤ d → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      ∃ Q : K[X],
        resultant F G d e = X ^ (r * s) * Q ∧
        Q.eval 0 = (-1 : K) ^ (s * (d - r)) *
          resultant (tangentCone F r) (tangentCone G s) r s *
          resultant (sliceTail F d r) (sliceTail G e s) (d - r) (e - s)) ∧
    (∀ {K : Type*} [CommRing K] (F G : (K[X])[X]) (d e r s : ℕ),
      r ≤ d → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      X ^ (r * s) ∣ resultant F G d e) ∧
    (∀ {K : Type*} [Field K] (F G : (K[X])[X]) (d e r s : ℕ),
      r ≤ d → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      (F.coeff d).coeff 0 ≠ 0 → (G.coeff e).coeff 0 ≠ 0 →
      (F.coeff r).coeff 0 ≠ 0 → (G.coeff s).coeff 0 ≠ 0 →
      IsCoprime (sliceTail F d r) (sliceTail G e s) →
      (¬ (X ^ (r * s + 1) ∣ resultant F G) ↔
        IsCoprime (tangentCone F r) (tangentCone G s))) ∧
    (∀ {K : Type*} [Field K] [IsAlgClosed K] (F G : (K[X])[X]) (d e r s : ℕ),
      r ≤ d → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      (F.coeff d).coeff 0 ≠ 0 → (G.coeff e).coeff 0 ≠ 0 →
      (F.coeff r).coeff 0 ≠ 0 → (G.coeff s).coeff 0 ≠ 0 →
      IsCoprime (sliceTail F d r) (sliceTail G e s) →
      (¬ (X ^ (r * s + 1) ∣ resultant F G) ↔
        ∀ t : K, (tangentCone F r).eval t ≠ 0 ∨ (tangentCone G s).eval t ≠ 0)) ∧
    (∀ {K : Type*} [Field K] (F G : (K[X])[X]) (d e r s : ℕ),
      1 ≤ r → r ≤ d → 1 ≤ s → s ≤ e → F.natDegree ≤ d → G.natDegree ≤ e →
      VanishesBelowOrder F r → VanishesBelowOrder G s →
      (F.coeff d).coeff 0 ≠ 0 → (G.coeff e).coeff 0 ≠ 0 →
      (F.coeff r).coeff 0 ≠ 0 → (G.coeff s).coeff 0 ≠ 0 →
      IsCoprime (sliceTail F d r) (sliceTail G e s) →
      ((X ∣ resultant F G ∧ ¬ (X ^ 2 ∣ resultant F G)) ↔
        (r = 1 ∧ s = 1 ∧ IsCoprime (tangentCone F 1) (tangentCone G 1)))) := by
  sorry

end OMA.S_mo_301030
