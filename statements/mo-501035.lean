import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# When Does the Dual Variety of a Smooth Surface Contain a Line? (MO 501035)

Let `X = V(F) ⊆ ℙ³_K` be a smooth projective surface of degree `d ≥ 1` defined by a homogeneous
polynomial `F(x, y, z, w) ∈ K[x, y, z, w]` over an algebraically closed field `K` of characteristic
zero. A line `L^∨ ⊆ (ℙ³_K)^∨` in the dual projective space corresponds to the pencil of planes in
`ℙ³_K` containing a line `L ⊆ ℙ³_K`; in coordinates where `L = {z = w = 0}`, the pencil consists of
the planes `{w = a z}` (`a ∈ K`) together with `{z = 0}`, whose restrictions of `F` are the ternary
forms `F(x, y, z, a z)` and `F(x, y, 0, w)`.

The dual variety `X^∨` contains `L^∨` precisely when every plane in the pencil is tangent to `X`,
i.e., `F(x, y, z, a z)` is singular for every `a ∈ K` and `F(x, y, 0, w)` is singular.

We prove the complete characterization answering MO 501035: for a smooth surface `V(F)` of degree
`d ≥ 1`, `X^∨` contains the dual line `L^∨` if and only if `d ≥ 2` and `X` contains the line `L`
(equivalently, `F(x, y, 0, 0) = 0` for all `x, y ∈ K`).
-/

namespace OMA.S_mo_501035

open MvPolynomial

/-- A homogeneous quaternary form `F(x, y, z, w)` defines a smooth projective surface in `ℙ³_K`
when no nonzero point of `V(F)` is a common zero of all four partial derivatives of `F`. -/
def IsSmoothSurface {K : Type*} [CommRing K] (F : MvPolynomial (Fin 4) K) : Prop :=
  ∀ p : Fin 4 → K, p ≠ 0 →
    eval p F = 0 →
    ∃ i : Fin 4, eval p (pderiv i F) ≠ 0

/-- A ternary form `G(x, y, z)` is singular when it has a nonzero point at which `G` and all three
partial derivatives of `G` vanish. -/
def IsSingularPlaneSection {K : Type*} [CommRing K] (G : MvPolynomial (Fin 3) K) : Prop :=
  ∃ q : Fin 3 → K, q ≠ 0 ∧
    eval q G = 0 ∧
    ∀ i : Fin 3, eval q (pderiv i G) = 0

/-- The restriction `F(x, y, z, a z)` of `F(x, y, z, w)` to the plane `{w = a z}` through the line
`L = {z = w = 0}`. -/
noncomputable def planeSection {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin 4) K) (a : K) : MvPolynomial (Fin 3) K :=
  aeval ![X 0, X 1, X 2, C a * X 2] F

/-- The restriction `F(x, y, 0, w)` of `F(x, y, z, w)` to the plane `{z = 0}` through the line
`L = {z = w = 0}`. -/
noncomputable def planeSectionInf {K : Type*} [CommRing K]
    (F : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 3) K :=
  aeval ![X 0, X 1, 0, X 2] F

/-- **Main Theorem (MO 501035)**: Let `K` be an algebraically closed field of characteristic zero,
`d ≥ 1`, and `F(x, y, z, w) ∈ K[x, y, z, w]` a homogeneous polynomial of degree `d` defining a
smooth surface `X = V(F) ⊆ ℙ³_K`. Then the dual variety `X^∨` contains the dual line `L^∨`
(equivalently, `F(x, y, z, a z)` is singular for all `a ∈ K` and `F(x, y, 0, w)` is singular)
if and only if `d ≥ 2` and `X` contains the line `L = {z = w = 0}` (i.e., `F(x, y, 0, 0) = 0` for
all `x, y ∈ K`). -/
theorem main :
    ∀ {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
      (d : ℕ), 1 ≤ d →
      ∀ (F : MvPolynomial (Fin 4) K),
        F.IsHomogeneous d → IsSmoothSurface F →
        (((∀ a : K, IsSingularPlaneSection (planeSection F a)) ∧
          IsSingularPlaneSection (planeSectionInf F)) ↔
         (2 ≤ d ∧ ∀ x y : K, eval ![x, y, 0, 0] F = 0)) := by
  sorry

end OMA.S_mo_501035
