import Mathlib

namespace OMA.S_mo_407625

open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise

abbrev Vec4 := Fin 4 → ℝ
abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev O4 := Matrix.orthogonalGroup (Fin 4) ℝ
abbrev SO4 := Matrix.specialOrthogonalGroup (Fin 4) ℝ

def unitSphere : Set Vec4 := {x | x ⬝ᵥ x = 1}

noncomputable def tangentProjection (x : Vec4) : Mat4 :=
  1 - Matrix.vecMulVec x x

noncomputable def coordinateVector (i : Fin 4) : Vec4 :=
  Pi.single i 1

noncomputable def covariantDerivative (h : Vec4 → Mat4) (x v : Vec4) : Mat4 :=
  let P := tangentProjection x
  P * (fderiv ℝ h x) (P *ᵥ v) * P

noncomputable def divergence (h : Vec4 → Mat4) (x : Vec4) : Vec4 :=
  ∑ i : Fin 4, covariantDerivative h x (coordinateVector i) *ᵥ coordinateVector i

noncomputable def roughLaplacian (h : Vec4 → Mat4) (x : Vec4) : Mat4 :=
  ∑ i : Fin 4,
    let v := coordinateVector i
    let w := tangentProjection x *ᵥ v
    covariantDerivative (fun y => covariantDerivative h y w) x v

def actsFreely (Γ : Subgroup SO4) : Prop :=
  ∀ a : Γ, a ≠ 1 → ∀ x ∈ unitSphere, ((a.val : Mat4) *ᵥ x) ≠ x

def IsTTEigenvalue (Γ : Subgroup SO4) (μ : ℝ) : Prop :=
  ∃ h : Vec4 → Mat4,
    ContDiffOn ℝ ∞ h {x | x ≠ 0} ∧
    (∃ x ∈ unitSphere, h x ≠ 0) ∧
    (∀ x ∈ unitSphere,
      (h x)ᵀ = h x ∧
      h x *ᵥ x = 0 ∧
      (h x).trace = 0 ∧
      divergence h x = 0 ∧
      roughLaplacian h x + μ • h x = 0) ∧
    (∀ (a : Γ) (x : Vec4), x ∈ unitSphere →
      let A : Mat4 := a.val
      h (A *ᵥ x) = A * h x * Aᵀ)

noncomputable def complexStructure : Mat4 :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

def IsConjugateIntoU2 (Γ : Subgroup SO4) : Prop :=
  ∃ q : O4, ∀ a : Γ,
    let B : Mat4 := q.val * (a.val : Mat4) * q.valᵀ
    B * complexStructure = complexStructure * B

/--
MathOverflow question 407625 by Zhiqiang.
https://mathoverflow.net/questions/407625

If the first nonzero eigenvalue of the rough Laplacian on transverse traceless
symmetric covariant two-tensors of a unit spherical space form is 6, its group
is conjugate in O(4) to a subgroup of U(2).

The question specifies sectional curvature 1, so the covering sphere is the
Euclidean unit sphere with its induced metric. Smooth tensors on the quotient
are represented by equivariant symmetric matrix fields on that sphere, extended
smoothly to punctured Euclidean space. The fields annihilate the radial direction
on the sphere, so they represent bilinear forms on its tangent spaces and their
matrix trace is the metric trace. Every smooth tangent tensor admits such an
extension by extending its ambient matrix values constantly along rays.
The question requires zero divergence and uses the equation Δh + λh = 0.
The covariant derivative projects both tensor indices and the differentiation
direction onto the tangent space. The projected coordinate vectors give the
tangent metric contraction for the divergence and the rough Laplacian. In each
second derivative the inner direction is first fixed at the base point as a
tangent vector w. The tangent projection of this fixed w has zero covariant
derivative there, so the sum computes the trace of the second covariant derivative
with the sign in the question. The first nonzero eigenvalue condition means 6 is
an eigenvalue and no smaller positive eigenvalue exists.

The asker's comment specifies conjugacy in O(4). The standard U(2) consists of
the orthogonal matrices commuting with multiplication by i in the real coordinates
of two complex coordinates.

Not stated here: a full classification of the groups, which is the broader
open-ended part of the question.

For the trivial group, a cyclic group of order five with rotation weights 1
and 2, and the quaternion group of order eight in SU(2), numerical controls
checked freeness and commutation with the complex structure for all group
elements. At three unit vectors, the field given by the outer product of Jx
with itself minus one third of the tangent projection had zero trace and
divergence to numerical precision and satisfied the equivariance check.
The largest entrywise residual in Δh + 6h was below 3 × 10⁻¹⁰ using a centered
finite difference for the outer derivative.

Scott's Theorem 4.10 and its remark give the group-theoretic conclusion.
https://courses.mai.liu.se/GU/TA1022/Scott.pdf#page=55
-/
theorem main :
    ∀ (Γ : Subgroup SO4) [Finite Γ], actsFreely Γ →
      (IsTTEigenvalue Γ 6 ∧ ∀ μ : ℝ, 0 < μ → IsTTEigenvalue Γ μ → 6 ≤ μ) →
      IsConjugateIntoU2 Γ := by
  sorry

end OMA.S_mo_407625
