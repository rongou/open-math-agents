import Mathlib

namespace OMA.S_mo_278462

open scoped unitInterval Topology
open Topology

abbrev SphereThree :=
  Quot (fun x y : I^Fin 3 => x ∈ Cube.boundary (Fin 3) ∧ y ∈ Cube.boundary (Fin 3))

abbrev Circle :=
  Quot (fun s t : I => (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))

def cubeToSphere : C(I^Fin 3, SphereThree) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

def sphereBase : SphereThree := cubeToSphere 0

abbrev cubeToSphere_boundary {x : I^Fin 3} (hx : x ∈ Cube.boundary (Fin 3)) :
    cubeToSphere x = sphereBase :=
  Quot.sound ⟨hx, ⟨0, Or.inl rfl⟩⟩

abbrev DoubleLoop {X : Type*} [TopologicalSpace X] (x : X) :=
  ↥(GenLoop (Fin 2) X x)

def suspensionFamily : C(I, DoubleLoop sphereBase) := by
  let uncurried : C(I × (I^Fin 2), SphereThree) :=
    cubeToSphere.comp ⟨fun p => Fin.cons p.1 p.2, by
      exact Continuous.finCons (A := fun _ : Fin 3 => I) (X := I × (I^Fin 2))
        continuous_fst continuous_snd⟩
  have mapsBoundary : ∀ t : I, uncurried.curry t ∈ GenLoop (Fin 2) SphereThree sphereBase := by
    intro t x hx
    obtain ⟨i, hi⟩ := hx
    exact cubeToSphere_boundary ⟨i.succ, by simpa using hi⟩
  exact ⟨fun t => ⟨uncurried.curry t, mapsBoundary t⟩,
    uncurried.curry.continuous.subtype_mk mapsBoundary⟩

abbrev suspensionFamily_endpoint {t : I} (ht : t = 0 ∨ t = 1) :
    suspensionFamily t = GenLoop.const := by
  apply GenLoop.ext
  intro x
  change cubeToSphere (Fin.cons t x) = sphereBase
  exact cubeToSphere_boundary ⟨0, by simpa using ht⟩

def doubleSuspension : C(Circle, DoubleLoop sphereBase) := by
  have h : ∀ s t : I, (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) →
      suspensionFamily s = suspensionFamily t :=
    fun _ _ h => (suspensionFamily_endpoint h.1).trans (suspensionFamily_endpoint h.2).symm
  exact ⟨Quot.lift suspensionFamily h, continuous_quot_lift h suspensionFamily.continuous⟩

abbrev HomotopyFiber {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (y : Y) :=
  {p : X × C(I, Y) // p.2 0 = f p.1 ∧ p.2 1 = y}

def fiberBase {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {x : X} {y : Y} (hf : f x = y) : HomotopyFiber f y :=
  ⟨(x, ContinuousMap.const I y), hf.symm, rfl⟩

def IsFundamentalClass {K : Type*} [TopologicalSpace K]
    (k : K) (f : C(SphereThree, K)) (hf : f sphereBase = k) : Prop :=
  ∃ e : HomotopyGroup.Pi 3 K k ≃* Multiplicative ℤ,
    e (Quotient.mk (GenLoop.Homotopic.setoid (Fin 3) k)
      ⟨f.comp cubeToSphere, fun _ hx => (congrArg f (cubeToSphere_boundary hx)).trans hf⟩)
      = Multiplicative.ofAdd 1

/--
MathOverflow 278462, asked by Samarkand.
https://mathoverflow.net/questions/278462

Is the homotopy fiber of the double suspension of the circle homotopy equivalent to
the double loop space of the homotopy fiber of a fundamental class map from the
3-sphere to K(ℤ, 3)?

The question's double suspension sentence uses the circle and the 3-sphere.
Here they are the interval with endpoints identified and the 3-cube with
boundary collapsed. The double suspension is the based adjoint of the
identification of the twice reduced suspension of the circle with that
cubical 3-sphere. Double loops are maps from the square that send its
boundary to the basepoint, with the compact-open subspace topology.

The opening sentence uses a fundamental class map to K(ℤ, 3). The target is
a path-connected Hausdorff CW model with trivial positive homotopy groups
outside degree 3. The composite with the 3-cube quotient represents a
generator of the infinite cyclic third homotopy group. Either generator is
allowed since the question specifies a fundamental class without an orientation.
The homotopy fibers in both sentences use paths from the image to the target
basepoint. The basepoint of the fiber of the fundamental class map is the
sphere basepoint with the constant path. The final sentence uses an ordinary
homotopy equivalence of spaces.

Not stated here: the two composites involving φ, which are separate questions
from the proposed equivalence of fibers.

Controls. On the 27-point grid with coordinates 0, 1/2 and 1, the cubical
boundary test agreed at every point with the condition that the circle
coordinate is an endpoint or the square coordinate is on the boundary.
Arone's comment identifies W(1) with the triple loop space of the
fundamental-class fiber. In degree one its homotopy group is ℤ/2, using
π₄(S³) ≅ ℤ/2 (https://arxiv.org/abs/2302.00151), whereas the double loop space has trivial fundamental group
because the fundamental class map induces an isomorphism on π₃.
-/
theorem main :
    ∀ {K : Type*} [TopologicalSpace K] [T2Space K] [PathConnectedSpace K]
    [Topology.CWComplex (Set.univ : Set K)] (k : K),
    (∀ n : ℕ, 0 < n → n ≠ 3 → Subsingleton (HomotopyGroup.Pi n K k)) →
    ∀ (f : C(SphereThree, K)) (hf : f sphereBase = k), IsFundamentalClass k f hf →
    Nonempty (ContinuousMap.HomotopyEquiv
      (HomotopyFiber doubleSuspension GenLoop.const)
      (DoubleLoop (fiberBase hf))) := by
  sorry

end OMA.S_mo_278462
