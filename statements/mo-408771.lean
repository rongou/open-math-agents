import Mathlib

namespace OMA.S_mo_408771

open scoped Manifold ContDiff
open Set Manifold

universe u v w

noncomputable section

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothEmbedding {A : Type u} {M : Type w}
    [TopologicalSpace A] [ChartedSpace (Model 2) A]
    [TopologicalSpace M] [ChartedSpace (Model 4) M] (f : A → M) : Prop :=
  IsSmoothEmbedding (𝓘(ℝ, Model 2)) (𝓘(ℝ, Model 4)) ∞ f

/-- A choice of positively oriented tangent basis at each point. In every chart the
sign relative to the chart coordinates is locally constant. -/
structure ManifoldOrientation (n : ℕ) (X : Type u)
    [TopologicalSpace X] [ChartedSpace (Model n) X]
    [IsManifold (𝓘(ℝ, Model n)) ∞ X] where
  basis (x : X) : Module.Basis (Fin n) ℝ (TangentSpace (𝓘(ℝ, Model n)) x)
  locallyConstant (c : atlas (Model n) X) : IsLocallyConstant (fun x : c.1.source =>
    0 < ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix
      (fun i => (tangentBundleCore (𝓘(ℝ, Model n)) X).coordChange
        (achart (Model n) (x : X)) c (x : X) (basis x i))).det)

variable {A : Type u} {B : Type v} {M : Type w}
    [TopologicalSpace A] [ChartedSpace (Model 2) A]
    [TopologicalSpace B] [ChartedSpace (Model 2) B]
    [TopologicalSpace M] [ChartedSpace (Model 4) M]

/-- The intersection points indexed by their unique preimages under the embeddings. -/
abbrev Intersection (f : A → M) (g : B → M) :=
  {p : A × B // f p.1 = g p.2}

section

variable [IsManifold (𝓘(ℝ, Model 2)) ∞ A] [IsManifold (𝓘(ℝ, Model 2)) ∞ B]
    [IsManifold (𝓘(ℝ, Model 4)) ∞ M]

/-- The determinant of the concatenated images of the two positive tangent bases,
expressed in a positive ambient basis. -/
def intersectionDet (oA : ManifoldOrientation 2 A) (oB : ManifoldOrientation 2 B)
    (oM : ManifoldOrientation 4 M) (f : A → M) (g : B → M)
    (p : Intersection f g) : ℝ :=
  ((oM.basis (f p.1.1)).toMatrix (Fin.addCases
    (fun i => mfderiv (𝓘(ℝ, Model 2)) (𝓘(ℝ, Model 4)) f p.1.1 (oA.basis p.1.1 i))
    (fun i => mfderiv (𝓘(ℝ, Model 2)) (𝓘(ℝ, Model 4)) g p.1.2 (oB.basis p.1.2 i)))).det

def Transverse (oA : ManifoldOrientation 2 A) (oB : ManifoldOrientation 2 B)
    (oM : ManifoldOrientation 4 M) (f : A → M) (g : B → M) : Prop :=
  ∀ p : Intersection f g, intersectionDet oA oB oM f g p ≠ 0

def algebraicIntersection (oA : ManifoldOrientation 2 A) (oB : ManifoldOrientation 2 B)
    (oM : ManifoldOrientation 4 M) (f : A → M) (g : B → M) : ℤ :=
  ({p : Intersection f g | 0 < intersectionDet oA oB oM f g p}.ncard : ℤ) -
  ({p : Intersection f g | intersectionDet oA oB oM f g p < 0}.ncard : ℤ)

end

/-- The isotopy is smooth jointly in time and position, with embedded time slices. -/
def SmoothIsotopic (f g : A → M) : Prop :=
  ∃ F : ℝ × A → M,
    ContMDiffOn ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, Model 2))) (𝓘(ℝ, Model 4)) ∞ F
      (Icc 0 1 ×ˢ univ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, SmoothEmbedding (fun a => F (t, a))) ∧
    (∀ a, F (0, a) = f a) ∧ (∀ a, F (1, a) = g a)

end

/--
Nick A., https://mathoverflow.net/questions/408771

The first question asks whether two transverse oriented surfaces in an oriented smooth
four-manifold can be smoothly isotoped so that their number of transverse intersections is
the absolute value of their integral algebraic intersection number.

The reference to the intersection form with integral coefficients uses the ordinary
fundamental classes of compact surfaces without boundary. Its value on these classes is
the signed count at the initial transverse intersection. Manifolds are taken to be
Hausdorff, second countable, and boundaryless, with the ambient manifold allowed to be
noncompact. Compactness of the surfaces and transversality give finite intersections.

The phrases concerning submanifolds, isotopy, and the smooth category are represented by
smooth embeddings and smooth one-parameter families of embeddings. The surfaces move
independently, carrying their orientations with them. The reference to cancelling pairs
of opposite signs gives the unsigned endpoint count and the absolute value on the right.
Local signs compare the two ordered tangent bases with the ambient orientation.

Numerical controls used the identity matrix and a single reflected basis vector, giving
determinants +1 and -1. For a sole intersection of either sign, an opposite-sign pair,
and an empty intersection, the counts were 1, 1, 2, and 0, while the absolute signed sums
were 1, 1, 0, and 0. A singular example gave determinant 0 and failed transversality.
For a geometric check, the images of the two factors in the quotient of S² × S² by the
diagonal antipodal involution give an opposite-sign pair in a closed oriented ambient
manifold. A lift of each sphere to the double cover gives complementary factor classes
with intersection number 1.

Not stated here: the follow-up requests for examples, sufficient conditions, and
references, and the separate existential question about zero intersection. The theorem
states the first, general realization question.
-/
theorem main :
    ∀ (A : Type u) (B : Type v) (M : Type w)
      [TopologicalSpace A] [ChartedSpace (Model 2) A] [IsManifold (𝓘(ℝ, Model 2)) ∞ A]
      [T2Space A] [SecondCountableTopology A] [CompactSpace A]
      [TopologicalSpace B] [ChartedSpace (Model 2) B] [IsManifold (𝓘(ℝ, Model 2)) ∞ B]
      [T2Space B] [SecondCountableTopology B] [CompactSpace B]
      [TopologicalSpace M] [ChartedSpace (Model 4) M] [IsManifold (𝓘(ℝ, Model 4)) ∞ M]
      [T2Space M] [SecondCountableTopology M]
      (oA : ManifoldOrientation 2 A) (oB : ManifoldOrientation 2 B)
      (oM : ManifoldOrientation 4 M) (f : A → M) (g : B → M),
      SmoothEmbedding f → SmoothEmbedding g → Transverse oA oB oM f g →
      ∃ (f' : A → M) (g' : B → M),
        SmoothIsotopic f f' ∧ SmoothIsotopic g g' ∧ Transverse oA oB oM f' g' ∧
        Nat.card (Intersection f' g') = (algebraicIntersection oA oB oM f g).natAbs := by
  sorry

end OMA.S_mo_408771
