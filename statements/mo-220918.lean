import Mathlib

/-!
# Are holomorphic quasi-positive line bundles on a Kähler manifold positive?

Wai, https://mathoverflow.net/questions/220918
Credit: @evnsnclr

Does every holomorphic quasi-positive line bundle on a compact Kähler manifold
admit an everywhere positive closed real (1,1)-form representing its first Chern class?

The final paragraph specifies a compact Kähler manifold. Its phrase
*holomorphic quasi-line bundles* refers to the quasi-positive line bundles
defined in the opening paragraph. We use Hausdorff finite-dimensional complex
manifolds without boundary, with a Kähler structure expressed by the existence
of a closed positive real (1,1)-form. A holomorphic line bundle is presented
by its nowhere-zero holomorphic transition functions on a trivializing open cover.

The opening paragraph defines quasi-positivity using a closed (1,1)-form
representing the Chern class, nonnegative everywhere and strictly positive
at some point. For a real two-form, type (1,1) means invariance under applying
the complex structure J to both arguments. Nonnegativity and strict positivity
are tested on pairs (v, Jv), with strict positivity required for every nonzero
v at the point in question. The sentence defining positive bundles similarly
uses strict positivity at every point.

The real first Chern class is represented by the normalized Chern curvature
of a smooth Hermitian metric. In a holomorphic frame of squared norm h this
form is d(d log h composed with J) divided by 4π. Another representative
differs from this form by the exterior derivative of a global smooth real
one-form.

Not stated here: The general compact complex case is discussed as background
in the second paragraph. The final paragraph's request for a proof or an
example is addressed by stating the implication to be proved or refuted.

YangMills gives a counterexample by pulling back an ample bundle to a
point blow-up. https://mathoverflow.net/a/221124

For a numerical control in the point blow-up of the projective plane, the
mixed Hessian of log(1 + |u|²(1 + |v|²)) was compared with the pullback of
the Fubini–Study matrix by (u,v) ↦ (u,uv). The matrices agree in exact
rational arithmetic at (0,0), (0,2), (1,0), (1,2), and (-2,3/2).
Their determinants vanish at the first two sample points and are positive
at the other three. Adding the Fubini–Study matrix in the v direction makes
the matrix positive definite at all five points.
-/

namespace OMA.S_mo_220918

open scoped ContDiff Manifold Topology

abbrev Coordinates (n : ℕ) := Fin n → ℂ

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- A smooth real differential form given by its coefficients in the manifold charts. -/
structure RealForm (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    (degree : ℕ) where
  coeff : M → Coordinates n → Coordinates n [⋀^Fin degree]→L[ℝ] ℝ
  smooth : ∀ x, ContDiffOn ℝ ∞ (coeff x) (chartAt (Coordinates n) x).target
  compatible : ∀ (x y p : M)
    (_ : p ∈ (chartAt (Coordinates n) x).source)
    (_ : p ∈ (chartAt (Coordinates n) y).source),
    let cx := chartAt (Coordinates n) x
    let cy := chartAt (Coordinates n) y
    coeff x (cx p) = (coeff y (cy p)).compContinuousLinearMap
      (fderiv ℝ (fun z => cy (cx.symm z)) (cx p))

def Closed (form : RealForm n M 2) : Prop :=
  ∀ x z, z ∈ (chartAt (Coordinates n) x).target → extDeriv (form.coeff x) z = 0

def IsTypeOneOne (form : RealForm n M 2) : Prop :=
  ∀ x z, z ∈ (chartAt (Coordinates n) x).target → ∀ v : Fin 2 → Coordinates n,
    form.coeff x z (fun i => Complex.I • v i) = form.coeff x z v

def Nonnegative (form : RealForm n M 2) : Prop :=
  ∀ x z, z ∈ (chartAt (Coordinates n) x).target → ∀ v : Coordinates n,
    0 ≤ form.coeff x z ![v, Complex.I • v]

def PositiveAt (form : RealForm n M 2) (p : M) : Prop :=
  ∀ v : Coordinates n, v ≠ 0 →
    0 < form.coeff p (chartAt (Coordinates n) p p) ![v, Complex.I • v]

def IsKahler (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] : Prop :=
  ∃ form : RealForm n M 2, Closed form ∧ IsTypeOneOne form ∧ ∀ p, PositiveAt form p

/-- On an overlap, frame j is frame i multiplied by the transition function from i to j. -/
structure HolomorphicLineBundle (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Coordinates n) M] where
  domain : M → Set M
  isOpen_domain : ∀ i, IsOpen (domain i)
  mem_domain : ∀ i, i ∈ domain i
  transition : M → M → M → ℂ
  holomorphic : ∀ i j, ContMDiffOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ, ℂ) ω
    (transition i j) (domain i ∩ domain j)
  nonzero : ∀ i j p, p ∈ domain i → p ∈ domain j → transition i j p ≠ 0
  self : ∀ i p, p ∈ domain i → transition i i p = 1
  cocycle : ∀ i j k p, p ∈ domain i → p ∈ domain j → p ∈ domain k →
    transition i j p * transition j k p = transition i k p

/-- The local squared frame norms of a smooth Hermitian metric. -/
structure HermitianMetric (L : HolomorphicLineBundle n M) where
  squaredNorm : M → M → ℝ
  positive : ∀ i p, p ∈ L.domain i → 0 < squaredNorm i p
  smooth : ∀ i x,
    let c := chartAt (Coordinates n) x
    ContDiffOn ℝ ∞ (fun z => squaredNorm i (c.symm z))
      (c.target ∩ c.symm ⁻¹' L.domain i)
  compatible : ∀ i j p, p ∈ L.domain i → p ∈ L.domain j →
    squaredNorm j p = ‖L.transition i j p‖ ^ 2 * squaredNorm i p

noncomputable def differentialCompJ (f : Coordinates n → ℝ) (z : Coordinates n) :
    Coordinates n [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Coordinates n) ℝ 0
    ((fderiv ℝ f z).comp (ContinuousLinearMap.lsmul ℝ ℂ Complex.I))

def RepresentsFirstChernClass (L : HolomorphicLineBundle n M) (form : RealForm n M 2) : Prop :=
  ∃ (h : HermitianMetric L) (α : RealForm n M 1), ∀ i x,
    let c := chartAt (Coordinates n) x
    ∀ z, z ∈ c.target → c.symm z ∈ L.domain i →
      form.coeff x z =
        (4 * Real.pi)⁻¹ •
          extDeriv (differentialCompJ fun w => Real.log (h.squaredNorm i (c.symm w))) z
        + extDeriv (α.coeff x) z

def IsQuasiPositive (L : HolomorphicLineBundle n M) : Prop :=
  ∃ form : RealForm n M 2, Closed form ∧ IsTypeOneOne form ∧
    RepresentsFirstChernClass L form ∧ Nonnegative form ∧ ∃ p, PositiveAt form p

def IsPositive (L : HolomorphicLineBundle n M) : Prop :=
  ∃ form : RealForm n M 2, Closed form ∧ IsTypeOneOne form ∧
    RepresentsFirstChernClass L form ∧ ∀ p, PositiveAt form p

theorem main :
    ∀ [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℂ, Coordinates n) ω M],
      IsKahler n M → ∀ L : HolomorphicLineBundle n M, IsQuasiPositive L → IsPositive L := by
  sorry

end OMA.S_mo_220918
