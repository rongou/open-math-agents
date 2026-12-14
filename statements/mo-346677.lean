import Mathlib

/-!
# Unique geodesics in Teichmüller space

Source: https://mathoverflow.net/questions/346677, asked by trisct.

For any closed Riemann surface of genus at least two, any two points of its
Teichmüller space are joined by a unique geodesic segment in the Teichmüller
metric. The question calls the space `straight, i.e. uniquely geodesic`.
Geodesic segments are parametrized by distance from the first endpoint.

The phrase `closed Riemann surface` is represented by a compact connected
Hausdorff surface with a complex atlas, without boundary. On such a surface
the first rational Betti number is twice the genus, so the lower bound is four.
In `T(S₀)` the underlying topological surface is fixed. Each marked surface
is pulled back along its marking to that carrier. Admissible atlases have an
orientation-preserving quasiconformal comparison homotopic to the identity
from the base, and two are equivalent by a biholomorphism homotopic to the
identity. The homotopy is between the underlying continuous maps.

The question grants the `Teichmuller theorem at my disposal`. The explicit
hypothesis records existence and uniqueness of extremals, their Beltrami form,
and existence and extremality of the deformations with a prescribed initial
quadratic differential and parameter. This is the formulation in Theorem 2.1
of Masur’s chapter, together with the extremality of Teichmüller maps.
https://math.uchicago.edu/~masur/chapter3.pdf

We use the normalization of the metric in Farb and Margalit, Section 11.8,
namely one half of the logarithm of the minimum dilatation. As in their
Section 11.1, the competitors are locally C¹ diffeomorphisms off finite sets.
This gives the usual minimum since the extremals belong to this class. The
dilatation bound uses the ratio of the major and minor axes of the image of
a unit circle under the derivative.
https://pagine.dm.unipi.it/~a019210/Farb%20Magalit_Primer%20on%20Teichmuller%20theory.pdf

Checks: Exact rational checks on planar stretches with Beltrami parameters
one third and three fifths gave relative dilatation two, the ratio of the
endpoint dilatations four and two. Composing two stretches of dilatation two
gave four for aligned axes and one for perpendicular stretching axes.

Not stated here: Where to find Kravetz’s paper, since that is a reference request.
-/

namespace OMA.S_mo_346677

open Set

universe u

variable {S : Type u} [TopologicalSpace S]

structure ComplexAtlas (S : Type u) [TopologicalSpace S] where
  charts : Set (OpenPartialHomeomorph S ℂ)
  covers : ∀ x : S, ∃ e ∈ charts, x ∈ e.source
  holomorphicTransition : ∀ e ∈ charts, ∀ e' ∈ charts,
    DifferentiableOn ℂ (e' ∘ e.symm) (e.target ∩ e.symm ⁻¹' e'.source)

noncomputable def firstBettiNumber (S : Type u) [TopologicalSpace S] : ℕ :=
  Module.finrank ℚ
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) 1).obj
      (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of S))

noncomputable def inCoordinates (e e' : OpenPartialHomeomorph S ℂ) (f : S → S) : ℂ → ℂ :=
  e' ∘ f ∘ e.symm

def markingHomotopic (f : S ≃ₜ S) : Prop :=
  ContinuousMap.Homotopic ⟨f, f.continuous⟩ (ContinuousMap.id S)

def HolomorphicBetween (A B : ComplexAtlas S) (f : S → S) : Prop :=
  ∀ e ∈ A.charts, ∀ e' ∈ B.charts,
    DifferentiableOn ℂ (inCoordinates e e' f) (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source))

noncomputable def complexLinearPart (D : ℂ →L[ℝ] ℂ) : ℂ :=
  (D 1 - Complex.I * D Complex.I) / 2

noncomputable def complexAntilinearPart (D : ℂ →L[ℝ] ℂ) : ℂ :=
  (D 1 + Complex.I * D Complex.I) / 2

def HasDilatationBound (A B : ComplexAtlas S) (f : S ≃ₜ S) (K : ℝ) : Prop :=
  1 ≤ K ∧ ∃ E : Finset S, ∀ x : S, x ∉ E →
    ∀ e ∈ A.charts, x ∈ e.source → ∀ e' ∈ B.charts, f x ∈ e'.source →
      let F := inCoordinates e e' f
      let D := fderiv ℝ F (e x)
      let a := ‖complexLinearPart D‖
      let b := ‖complexAntilinearPart D‖
      ContDiffAt ℝ 1 F (e x) ∧ b < a ∧ a + b ≤ K * (a - b)

def MarkedStructures (base : ComplexAtlas S) :=
  {A : ComplexAtlas S // ∃ (f : S ≃ₜ S) (K : ℝ),
    markingHomotopic f ∧ HasDilatationBound base A f K}

def markedEquivalent {base : ComplexAtlas S} (X Y : MarkedStructures base) : Prop :=
  ∃ f : S ≃ₜ S, markingHomotopic f ∧
    HolomorphicBetween X.val Y.val f ∧ HolomorphicBetween Y.val X.val f.symm

def TeichmullerSpace (base : ComplexAtlas S) :=
  Quot (markedEquivalent (base := base))

noncomputable def teichmullerDist {base : ComplexAtlas S} (X Y : TeichmullerSpace base) : ℝ :=
  Real.log (sInf {K : ℝ | ∃ f : S ≃ₜ S, markingHomotopic f ∧
    HasDilatationBound (Quot.out X).val (Quot.out Y).val f K}) / 2

structure QuadraticDifferential (A : ComplexAtlas S) where
  coeff : OpenPartialHomeomorph S ℂ → ℂ → ℂ
  holomorphic : ∀ e ∈ A.charts, DifferentiableOn ℂ (coeff e) e.target
  transition : ∀ e ∈ A.charts, ∀ e' ∈ A.charts, ∀ z ∈ e.target,
    e.symm z ∈ e'.source →
      coeff e z = coeff e' (e' (e.symm z)) * (deriv (e' ∘ e.symm) z) ^ 2

def QuadraticDifferential.IsNonzero {A : ComplexAtlas S} (q : QuadraticDifferential A) : Prop :=
  ∃ e ∈ A.charts, ∃ z ∈ e.target, q.coeff e z ≠ 0

def HasInitialDifferential {A B : ComplexAtlas S} (f : S ≃ₜ S)
    (q : QuadraticDifferential A) (k : ℝ) : Prop :=
  ∃ E : Finset S, ∀ x : S, x ∉ E →
    ∀ e ∈ A.charts, x ∈ e.source → ∀ e' ∈ B.charts, f x ∈ e'.source →
      let D := fderiv ℝ (inCoordinates e e' f) (e x)
      let c := q.coeff e (e x)
      c ≠ 0 ∧ complexAntilinearPart D / complexLinearPart D =
        (k : ℂ) * (star c) / (‖c‖ : ℂ)

def IsExtremal (A B : ComplexAtlas S) (f : S ≃ₜ S) : Prop :=
  markingHomotopic f ∧ ∃ K : ℝ, HasDilatationBound A B f K ∧
    ∀ (g : S ≃ₜ S) (L : ℝ), markingHomotopic g → HasDilatationBound A B g L → K ≤ L

def TeichmullerTheorem (base : ComplexAtlas S) : Prop :=
  (∀ X Y : MarkedStructures base, ∃! f : S ≃ₜ S, IsExtremal X.val Y.val f) ∧
  (∀ (X Y : MarkedStructures base) (f : S ≃ₜ S), IsExtremal X.val Y.val f →
    HasDilatationBound X.val Y.val f 1 ∨
      ∃ (q : QuadraticDifferential X.val) (k : ℝ), q.IsNonzero ∧ k ∈ Ioo 0 1 ∧
        HasInitialDifferential (B := Y.val) f q k) ∧
  (∀ (X : MarkedStructures base) (q : QuadraticDifferential X.val) (k : ℝ),
    q.IsNonzero → k ∈ Ioo 0 1 → ∃ (Y : MarkedStructures base) (f : S ≃ₜ S),
      IsExtremal X.val Y.val f ∧ HasInitialDifferential (B := Y.val) f q k)

def GeodesicBetween {base : ComplexAtlas S} (X Y : TeichmullerSpace base)
    (γ : Icc (0 : ℝ) (teichmullerDist X Y) → TeichmullerSpace base) : Prop :=
  (∃ s : Icc (0 : ℝ) (teichmullerDist X Y), (s : ℝ) = 0 ∧ γ s = X) ∧
  (∃ t : Icc (0 : ℝ) (teichmullerDist X Y), (t : ℝ) = teichmullerDist X Y ∧ γ t = Y) ∧
  ∀ s t, teichmullerDist (γ s) (γ t) = dist (s : ℝ) (t : ℝ)

theorem main : ∀ [CompactSpace S] [ConnectedSpace S] [T2Space S]
    (base : ComplexAtlas S) (_ : 4 ≤ firstBettiNumber S) (_ : TeichmullerTheorem base),
    ∀ X Y : TeichmullerSpace base,
      ∃! γ : Icc (0 : ℝ) (teichmullerDist X Y) → TeichmullerSpace base,
        GeodesicBetween X Y γ := by
  sorry

end OMA.S_mo_346677
