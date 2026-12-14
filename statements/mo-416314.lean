import Mathlib

/-!
# Chern number for curves in a toric variety

Source: https://mathoverflow.net/questions/416314
Asked by Anon.

For a holomorphic curve from the complex projective line into a smooth toric
variety that meets the dense torus, the first Chern number of the pulled-back
tangent bundle equals the sum of the intersection numbers with the closures
of the codimension-one torus orbits.

The phrase non-singular toric variety is represented by its standard finite
cover by invariant smooth affine toric charts, with models
ℂ^k × (ℂˣ)^(n-k) and changes of torus basis given by unimodular integer
matrices. The charts all contain the identity of the dense torus. The
closures of the orbits of points with exactly one zero chart coordinate
are the boundary divisors Y_i in the question. Repeated presentations of
the same divisor designate a single divisor. The Hausdorff topology is
the topology of the associated complex manifold of the toric variety.

For the holomorphic curve from ℙ¹, the source is the Riemann sphere, using
translated affine coordinates at finite points and the reciprocal
coordinate at infinity. Intersections with each Y_i are counted with
multiplicity, using the order of the pullback of a local coordinate equation.
The Chern number is the degree of the determinant line of u^*TX. It is
computed from the divisor of the holomorphic section obtained by wedging
the infinitesimal torus action fields and pulling back along u. This section
is nonzero at any point mapped into the dense torus, as required by the
question. The local determinant is taken in the coordinate frame of the
tangent bundle. Both degree and intersection use sums over their finite
supports.

Numerical controls used the exact monomial orders of the chart
determinants and the pulled-back boundary coordinate equations. For
[s:t] ↦ [s²:t²] into ℙ¹, the determinant orders were 2 and 2, and the
two divisor totals were 2 and 2. For [s:t] ↦ [s²:st:t²] into ℙ², the
determinant orders were 3 and 3, and the three divisor totals were
2, 2, and 2.
-/

namespace OMA.S_mo_416314

open scoped BigOperators

abbrev Torus (n : ℕ) := Fin n → ℂˣ
abbrev Coordinates (n : ℕ) := Fin n → ℂ

def character {n : ℕ} (weights : Fin n → ℤ) (t : Torus n) : ℂ :=
  ∏ j, ((t j ^ weights j : ℂˣ) : ℂ)

structure ToricChart (n : ℕ) (X : Type*) [TopologicalSpace X]
    [MulAction (Torus n) X] where
  coords : OpenPartialHomeomorph X (Coordinates n)
  invertibleCoords : Finset (Fin n)
  weights : Matrix (Fin n) (Fin n) ℤ
  unimodular : IsUnit weights.det
  target_eq : coords.target = {z | ∀ i ∈ invertibleCoords, z i ≠ 0}
  invariant : ∀ (t : Torus n) {x : X}, x ∈ coords.source → t • x ∈ coords.source
  equivariant : ∀ (t : Torus n) {x : X}, x ∈ coords.source → ∀ i,
    coords (t • x) i = character (weights i) t * coords x i

structure SmoothToricVariety (n : ℕ) (X : Type*) [TopologicalSpace X]
    [MulAction (Torus n) X] where
  identityPoint : X
  chartCount : ℕ
  charts : Fin chartCount → ToricChart n X
  cover : ∀ x : X, ∃ k, x ∈ (charts k).coords.source
  identity_mem : ∀ k, identityPoint ∈ (charts k).coords.source
  identity_coords : ∀ k, (charts k).coords identityPoint = fun _ => 1
  analytic_transition : ∀ (k l : Fin chartCount) {x : X},
    x ∈ (charts k).coords.source → x ∈ (charts l).coords.source →
      AnalyticAt ℂ (fun z => (charts l).coords ((charts k).coords.symm z))
        ((charts k).coords x)

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [MulAction (Torus n) X]

def orbit (x : X) : Set X :=
  Set.range fun t : Torus n => t • x

def coordinateDivisor (C : ToricChart n X) (i : Fin n) : Set X :=
  closure (orbit (n := n) (C.coords.symm (fun j => if j = i then 0 else 1)))

def boundaryDivisors (V : SmoothToricVariety n X) : Set (Set X) :=
  {D | ∃ (k : Fin V.chartCount) (i : Fin n), i ∉ (V.charts k).invertibleCoords ∧
    coordinateDivisor (V.charts k) i = D}

noncomputable def chartAt (V : SmoothToricVariety n X) (x : X) : ToricChart n X :=
  V.charts (Classical.choose (V.cover x))

abbrev ProjectiveLine := OnePoint ℂ

noncomputable def sphereParameter (p : ProjectiveLine) (z : ℂ) : ProjectiveLine := by
  classical
  exact p.elim (if z = 0 then OnePoint.infty else OnePoint.some z⁻¹)
    (fun a => OnePoint.some (a + z))

def IsHolomorphicCurve (V : SmoothToricVariety n X) (u : ProjectiveLine → X) : Prop :=
  Continuous u ∧ ∀ (p : ProjectiveLine) (k : Fin V.chartCount),
    u p ∈ (V.charts k).coords.source →
      AnalyticAt ℂ (fun z => (V.charts k).coords (u (sphereParameter p z))) 0

noncomputable def expTorus (v : Coordinates n) : Torus n :=
  fun j => Units.mk0 (Complex.exp (v j)) (Complex.exp_ne_zero (v j))

/-- The local coefficient of the wedge of the infinitesimal action fields. -/
noncomputable def tangentDeterminant (C : ToricChart n X) (x : X) : ℂ :=
  (Matrix.of fun i j : Fin n =>
    deriv (fun z : ℂ => C.coords (expTorus (Pi.single j z) • x) i) 0).det

noncomputable def firstChernNumber (V : SmoothToricVariety n X)
    (u : ProjectiveLine → X) : ℤ :=
  ∑ᶠ p : ProjectiveLine,
    (analyticOrderNatAt
      (fun z => tangentDeterminant (chartAt V (u p)) (u (sphereParameter p z))) 0 : ℤ)

noncomputable def localIntersection (C : ToricChart n X)
    (u : ProjectiveLine → X) (p : ProjectiveLine) (D : Set X) : ℤ := by
  classical
  exact ∑ i ∈ Finset.univ.filter
      (fun i => i ∉ C.invertibleCoords ∧ coordinateDivisor C i = D),
    (analyticOrderNatAt (fun z => C.coords (u (sphereParameter p z)) i) 0 : ℤ)

noncomputable def intersectionNumber (V : SmoothToricVariety n X)
    (u : ProjectiveLine → X) (D : Set X) : ℤ :=
  ∑ᶠ p : ProjectiveLine, localIntersection (chartAt V (u p)) u p D

theorem main :
    ∀ {n : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
      [MulAction (Torus n) X] (V : SmoothToricVariety n X) (u : ProjectiveLine → X),
      IsHolomorphicCurve V u →
      (∃ p, u p ∈ orbit (n := n) V.identityPoint) →
      firstChernNumber V u =
        ∑ᶠ D : boundaryDivisors V, intersectionNumber V u D.val := by
  sorry

end OMA.S_mo_416314
