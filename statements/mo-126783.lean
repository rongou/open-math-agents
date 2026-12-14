import Mathlib

/-!
# Homology classes represented by J-holomorphic curves

Hwang, https://mathoverflow.net/questions/126783.

The edited question asks whether, on a fixed almost complex manifold, adding
any integral torsion class to the class of a J-holomorphic curve always
gives the class of a J-holomorphic curve.

The opening sentences specify a compact Riemann surface and an almost
complex manifold. The source has the usual connected, boundaryless complex
one-dimensional convention. The target ranges over finite-dimensional
smooth manifolds with a smooth almost complex structure. Both manifolds
have the usual Hausdorff and second countable conventions. The source
may vary between the two representatives,
as in the edit, which asks for a J-holomorphic curve representing the sum
with arbitrary source and genus. The defining equation uses the real
differential of the map and permits constant maps.

The notation u_*[Σ] uses integral singular homology and the fundamental
class with the complex orientation. A relative representative for its
local orientation class is a single positive chart triangle containing the
chosen point in its interior. On a compact connected oriented surface the
image at one point determines the fundamental class. The definition uses
an absolute cycle whose difference from that triangle is supported in the
punctured surface, which expresses equality in relative homology.

In the Enriques example, the generic fiber represents A = 2f₁ = 2f₂
and the order-two shift B = f₂ − f₁ gives the mixed class f₁ + f₂.
I checked the d = 2 arithmetic in ℤ × ℤ/2. The doubled classes both
have coordinates (2, 0) and the mixed class has coordinates (2, 1).
Oberdieck excludes the mixed class for connected curves.
https://arxiv.org/html/2305.11115v3#A3

An elementary counterexample uses a product of an elliptic curve with
X = ((ℂˣ × ℂˣ) / ((z, w) ∼ (−z, w⁻¹))) × ℂˣ, where ℂˣ is the
punctured complex plane. The invariant holomorphic functions z²,
w + w⁻¹, z(w − w⁻¹) and the last coordinate separate points of X.
Every compact connected holomorphic curve has constant projection to X.
The elliptic slice supplies A and the real torus at z = 1 in an X slice
supplies B. I checked the four oriented triangles of the torus square
presentation. The boundary coefficients cancel, reflection in the w
coordinate negates the chain, and the cup product of the two mod-two
cocycles from squaring the w and last coordinates evaluates to one.
The path from z = 1 to z = −1 realizes that reflection in X.

Not stated here: the original free-part question was superseded by the
edit. The reference to Gromov–Witten invariants motivates the edit.
-/

namespace OMA.S_mo_126783

open AlgebraicTopology CategoryTheory
open scoped ContDiff Manifold Simplicial

universe u

noncomputable abbrev integralCoefficients : ModuleCat.{u} ℤ :=
  ModuleCat.of ℤ (ULift.{u} ℤ)

noncomputable abbrev chains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj integralCoefficients

noncomputable abbrev homologyTwo : TopCat.{u} ⥤ ModuleCat.{u} ℤ :=
  (singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj integralCoefficients

noncomputable def simplexChain {S : TopCat.{u}}
    (σ : C(stdSimplex ℝ (Fin 3), S)) : (chains.obj S).X 2 :=
  (TopCat.toSSet.obj S).ιChainComplex (R := integralCoefficients)
    ((S.toSSetObjEquiv (Opposite.op ⦋2⦌)).symm σ) (ULift.up (1 : ℤ))

def positiveChartTriangle {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (x : S) (σ : C(stdSimplex ℝ (Fin 3), S)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ t : stdSimplex ℝ (Fin 3),
    σ t ∈ (chartAt ℂ x).source ∧
    chartAt ℂ x (σ t) = chartAt ℂ x x +
      (r : ℂ) * (((t.val 1 - 1 / 3 : ℝ) : ℂ) +
        ((t.val 2 - 1 / 3 : ℝ) : ℂ) * Complex.I)

def isFundamentalClass {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (a : homologyTwo.obj (TopCat.of S)) : Prop :=
  ∃ (x : S) (σ : C(stdSimplex ℝ (Fin 3), S)),
    positiveChartTriangle x σ ∧
    ∃ (c : (chains.obj (TopCat.of S)).cycles 2)
      (d : (chains.obj (TopCat.of {y : S // y ≠ x})).X 2),
      (chains.obj (TopCat.of S)).homologyπ 2 c = a ∧
      (chains.obj (TopCat.of S)).iCycles 2 c =
        simplexChain (S := TopCat.of S) σ +
        (chains.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)).f 2 d

structure AlmostComplex (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type u) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] where
  J : (p : M) → TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p
  sq : ∀ p v, J p (J p v) = -v
  smooth : ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
    (fun p : TangentBundle 𝓘(ℝ, E) M ↦
      (⟨p.1, J p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) M))

def Represents {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M]
    (J : AlmostComplex E M) (A : homologyTwo.obj (TopCat.of M)) : Prop :=
  ∃ (S : Type u) (top : TopologicalSpace S) (atlas : ChartedSpace ℂ S),
    letI := top
    letI := atlas
    T2Space S ∧ SecondCountableTopology S ∧ CompactSpace S ∧ ConnectedSpace S ∧
    IsManifold 𝓘(ℂ, ℂ) ω S ∧
    ∃ (f : C(S, M)) (a : homologyTwo.obj (TopCat.of S)),
      isFundamentalClass a ∧ MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f ∧
      (∀ (p : S) (v : TangentSpace 𝓘(ℝ, ℂ) p),
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f p (Complex.I * (show ℂ from v)) =
          J.J (f p) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f p v)) ∧
      homologyTwo.map (TopCat.ofHom f) a = A

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (J : AlmostComplex E M) (A B : homologyTwo.obj (TopCat.of M))
    (_ : Represents J A) (_ : ∃ k : ℕ, 0 < k ∧ k • B = 0),
    Represents J (A + B) := by
  sorry

end OMA.S_mo_126783
