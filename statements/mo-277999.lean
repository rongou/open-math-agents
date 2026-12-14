import Mathlib

namespace OMA.S_mo_277999

open scoped ContDiff Manifold Quaternion

universe u

abbrev Model (m : ℕ) := EuclideanSpace ℝ (Fin (4 * m))

abbrev Endomorphism (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E

abbrev Bilinear (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E →L[ℝ] E →L[ℝ] F

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def quaternionicSpan (I J : Endomorphism E) : Submodule ℝ (Endomorphism E) :=
  Submodule.span ℝ {I, J, I.comp J}

noncomputable def curvature (Γ : E → Bilinear E E) (x U V W : E) : E :=
  fderiv ℝ Γ x U V W - fderiv ℝ Γ x V U W
    + Γ x U (Γ x V W) - Γ x V (Γ x U W)

def IsParallel (Γ : E → Bilinear E E) (Q : E → Submodule ℝ (Endomorphism E))
    (A : E → Endomorphism E) (x : E) : Prop :=
  ∀ U, fderiv ℝ A x U + (Γ x U).comp (A x) - (A x).comp (Γ x U) ∈ Q x

def IsLeviCivitaAt (g : E → Bilinear E ℝ) (Γ : E → Bilinear E E) (x : E) : Prop :=
  ∀ U V W, Γ x U V = Γ x V U ∧
    fderiv ℝ g x U V W = g x (Γ x U V) W + g x V (Γ x U W)

end Coordinates

def PositiveScalarAt {m : ℕ} (g : Model m → Bilinear (Model m) ℝ)
    (Γ : Model m → Bilinear (Model m) (Model m)) (x : Model m) : Prop :=
  ∃ e : Module.Basis (Fin (4 * m)) ℝ (Model m),
    (∀ i j, g x (e i) (e j) = if i = j then 1 else 0) ∧
    0 < ∑ i, ∑ j, g x (curvature Γ x (e i) (e j) (e j)) (e i)

section Manifolds

variable {m : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model m) M]

def IsPositiveQuaternionKahler (g : M → Bilinear (Model m) ℝ)
    (Q : M → Submodule ℝ (Endomorphism (Model m))) : Prop :=
  ∀ p : M, ∃ V : Set (Model m), IsOpen V ∧ chartAt (Model m) p p ∈ V ∧
    V ⊆ (chartAt (Model m) p).target ∧
    ∃ (gLocal : Model m → Bilinear (Model m) ℝ)
      (Γ : Model m → Bilinear (Model m) (Model m))
      (I J : Model m → Endomorphism (Model m)),
      ContDiffOn ℝ ∞ gLocal V ∧ ContDiffOn ℝ ∞ Γ V ∧
      ContDiffOn ℝ ∞ I V ∧ ContDiffOn ℝ ∞ J V ∧
      let chart := chartAt (Model m) p
      let QLocal := fun y => quaternionicSpan (I y) (J y)
      ∀ y ∈ V,
        let x := chart.symm y
        let D : Endomorphism (Model m) := mfderiv 𝓘(ℝ, Model m) 𝓘(ℝ, Model m)
          (chart.symm : Model m → M) y
        (∀ U W, gLocal y U W = g x (D U) (D W)) ∧
        {A | ∃ B ∈ QLocal y, A = D.comp B} = {A | ∃ B ∈ Q x, A = B.comp D} ∧
        (I y).comp (I y) = -ContinuousLinearMap.id ℝ (Model m) ∧
        (J y).comp (J y) = -ContinuousLinearMap.id ℝ (Model m) ∧
        (I y).comp (J y) = -(J y).comp (I y) ∧
        (∀ A ∈ QLocal y, ∀ U W, gLocal y (A U) W + gLocal y U (A W) = 0) ∧
        IsLeviCivitaAt gLocal Γ y ∧ IsParallel Γ QLocal I y ∧
        IsParallel Γ QLocal J y ∧ PositiveScalarAt gLocal Γ y

abbrev QuaternionicProjective (n : ℕ) :=
  Projectivization (ℍ[ℝ]) (Fin (n + 1) → ℍ[ℝ])

noncomputable instance (n : ℕ) : TopologicalSpace (QuaternionicProjective n) :=
  TopologicalSpace.coinduced
    (Projectivization.mk' (ℍ[ℝ]) : {v : Fin (n + 1) → ℍ[ℝ] // v ≠ 0} →
      QuaternionicProjective n) inferInstance

abbrev Affine (n : ℕ) := Fin n → ℍ[ℝ]

def affineDomain {n : ℕ} (i : Fin (n + 1)) : Set (QuaternionicProjective n) :=
  {p | p.rep i ≠ 0}

noncomputable def affineCoordinates {n : ℕ} (i : Fin (n + 1))
    (p : QuaternionicProjective n) : Affine n :=
  fun j => (p.rep i)⁻¹ * p.rep (i.succAbove j)

def IsQuaternionicEmbedding {n : ℕ} (Q : M → Submodule ℝ (Endomorphism (Model m)))
    (f : M → QuaternionicProjective n) : Prop :=
  Topology.IsEmbedding f ∧
    ∀ i : Fin (n + 1),
      let U := f ⁻¹' affineDomain i
      let coordinateMap := affineCoordinates i ∘ f
      ContMDiffOn 𝓘(ℝ, Model m) 𝓘(ℝ, Affine n) ∞ coordinateMap U ∧
      ∀ x ∈ U,
        let D : Model m →L[ℝ] Affine n := mfderivWithin
          𝓘(ℝ, Model m) 𝓘(ℝ, Affine n) coordinateMap U x
        Function.Injective D ∧
        {F | ∃ A ∈ Q x, F = D.comp A} =
          {F : Model m →L[ℝ] Affine n |
            ∃ q : ℍ[ℝ], q.re = 0 ∧ ∀ v j, F v j = q * D v j}

end Manifolds

/--
Malkoun, https://mathoverflow.net/questions/277999.

The claim is that every quaternion-Kähler manifold of real dimension 4m
with positive scalar curvature admits a quaternionic embedding into
quaternionic projective n-space for some n.

The first sentence uses the usual convention of a smooth, Hausdorff,
second-countable manifold without boundary. Quaternion-Kähler uses the
dimension convention m ≥ 2 and a Riemannian metric with a parallel
rank-three quaternionic structure, as in
https://link.springer.com/article/10.1007/s00208-024-03028-y.
The local metric is positive definite by the existence of the orthonormal
basis. Scalar curvature is pointwise the trace of Ricci in that basis,
with R(U,V) = [∇_U,∇_V] − ∇_[U,V].

In the second sentence and the remark on quaternionic mappings, an embedding
is a smooth immersion and a topological embedding, with its differential
identifying the source quaternionic structure with the one induced from
the target. This is the quaternionic-map convention of Ianuş, Marchiafava,
Ornea and Pantilie, https://arxiv.org/abs/0801.4587, Definition 2.4.
Homogeneous coordinates use left quaternionic lines, so the target structure
in each affine chart consists of left multiplication by imaginary quaternions.
Projective space carries the quotient topology of the nonzero vectors.

Not stated here: the follow-up asks for necessary and sufficient conditions
in the case of a negative answer and is separate from the initial existence
question. The remark supplies context for the map convention.

Numerical controls used complex 2 by 2 matrices for quaternion arithmetic.
For the linear inclusion HP² → HP³, at [1,i,j] in all three common affine
charts, normalizing left-rescaled representatives gave the same coordinates.
The inclusion appended a zero coordinate and its derivative commuted with
left multiplication by i, j and k on the quaternion basis vectors.
At the origin of the standard Grassmannian Gr₂(ℂ⁴) graph chart, the scalar
trace and the independent symmetric-space bracket-norm sum both gave 64
with the real Frobenius metric at the origin. With A = diag(1,2), the trace
of A⁻¹ R(A,Ai)A was 12i. Quaternion matrices have real trace, so the
curvature vector leaves the quaternionic tangent line Aℍ. By Bryant’s
rigidity comments, an embedding would pull back a projective line tangent
to the image of Aℍ to a local totally geodesic submanifold. This would make
Aℍ curvature invariant. The Grassmannian is a compact example of real
dimension eight.
-/
theorem main :
    ∀ (m : ℕ), 2 ≤ m → ∀ (M : Type u)
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Model m) M] [IsManifold 𝓘(ℝ, Model m) ∞ M]
    (g : M → Bilinear (Model m) ℝ) (Q : M → Submodule ℝ (Endomorphism (Model m))),
    IsPositiveQuaternionKahler g Q →
    ∃ (n : ℕ) (f : M → QuaternionicProjective n), IsQuaternionicEmbedding Q f := by
  sorry

end OMA.S_mo_277999
