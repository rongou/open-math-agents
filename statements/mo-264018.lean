import Mathlib

namespace OMA.S_mo_264018

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance (M : VonNeumannAlgebra H) :
    IsClosed (M.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  rw [M.coe_toStarSubalgebra, ← M.centralizer_centralizer]
  exact Set.isClosed_centralizer _

/-- The center of a factor consists of scalar multiples of the identity. -/
def IsFactor (M : VonNeumannAlgebra H) : Prop :=
  ∀ x : M.toStarSubalgebra, (∀ y : M.toStarSubalgebra, Commute x y) →
    ∃ z : ℂ, x = algebraMap ℂ M.toStarSubalgebra z

/-- In type II every nonzero projection has a proper nonzero subprojection. -/
def HasNoMinimalProjections (M : VonNeumannAlgebra H) : Prop :=
  ∀ p : M.toStarSubalgebra, IsStarProjection p → p ≠ 0 →
    ∃ q : M.toStarSubalgebra, IsStarProjection q ∧ q ≠ 0 ∧ q < p

/-- Normality is preservation of suprema of nonempty upward directed sets of positive operators. -/
structure FaithfulNormalTracialState (M : VonNeumannAlgebra H) where
  toLinearMap : M.toStarSubalgebra →ₗ[ℂ] ℂ
  normalized : toLinearMap 1 = 1
  positive : ∀ x : M.toStarSubalgebra, 0 ≤ x →
    0 ≤ (toLinearMap x).re ∧ (toLinearMap x).im = 0
  tracial : ∀ x y : M.toStarSubalgebra, toLinearMap (x * y) = toLinearMap (y * x)
  faithful : ∀ x : M.toStarSubalgebra, 0 ≤ x → (toLinearMap x).re = 0 → x = 0
  normal : ∀ (s : Set M.toStarSubalgebra) (x : M.toStarSubalgebra),
    s.Nonempty → DirectedOn (· ≤ ·) s → (∀ y ∈ s, 0 ≤ y) → IsLUB s x →
    IsLUB ((fun y => (toLinearMap y).re) '' s) (toLinearMap x).re

/-- The analytic extension of the Fuglede–Kadison determinant on positive operators. -/
noncomputable def fugledeKadisonDet {M : VonNeumannAlgebra H}
    (τ : FaithfulNormalTracialState M) (A : M.toStarSubalgebra) : ℝ :=
  sInf ((fun ε : ℝ => Real.exp (τ.toLinearMap (CFC.log (A + ε • 1))).re) ''
    Set.Ioi 0)

/--
MathOverflow 264018, asked by nsoum. https://mathoverflow.net/questions/264018

For positive operators A and B in a type II₁ factor, the Fuglede–Kadison
determinant of A + B is at least the sum of the determinants of A and B.
The question's phrase ‘positive operators A, B in a II₁-factor’ uses the
positive-semidefinite order from its opening matrix example, so zero and
singular operators are included. The type II₁ factor is represented as a
von Neumann algebra with scalar center, no minimal projections, and a
faithful normal tracial state, as named in the asker's comment. The state
is normalized to agree with the question's n-th root of the matrix
determinant. The infimum over ε > 0 of exp(τ(log(A + ε I))) gives the
analytic extension to singular operators.

Numerical controls compared the regularized formula at ε = 10⁻⁸ with the
square root of the ordinary determinant for two-by-two diagonal matrices.
For diagonals (1, 4) and (4, 1), the unshifted left and right sides are
5 and 4. For complementary rank-one projections they are 1 and 0. For
(2, 2) and (3, 3) they are both 5. For (1, 0) and (2, 0) they are both 0.

Not stated here: The request for an original reference is bibliographic.
Arveson's 1967 Corollary 4.3.3 gives the inequality.
https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-arveson/1960s/1967_Analyticity_in_operator_algebras.pdf#page=31
-/
theorem main :
    ∀ (M : VonNeumannAlgebra H), IsFactor M → HasNoMinimalProjections M →
    ∀ (τ : FaithfulNormalTracialState M) (A B : M.toStarSubalgebra), 0 ≤ A → 0 ≤ B →
    fugledeKadisonDet τ A + fugledeKadisonDet τ B ≤ fugledeKadisonDet τ (A + B) := by
  sorry

end OMA.S_mo_264018
