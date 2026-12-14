import Mathlib

/-!
# Will the transgression formula for superconnections give back the transgression formula of connections?

Source: https://mathoverflow.net/questions/296120
Asked by Zhaoting Wei. Credit: @evnsnclr

Does the ordinary Chern character transgression form for two connections on a
smooth vector bundle equal the superconnection transgression form on its doubled bundle?

The opening sentence gives a vector bundle on a smooth manifold. We use
finite-dimensional, Hausdorff, second-countable smooth manifolds without
boundary and allow real and complex bundles via RCLike. A covering atlas of
coordinate charts and smooth local frames represents the bundle. Connection
represents a smooth connection as local matrices for d + A, with the change
of frame law on overlaps. The sentence introducing the ordinary transgression
specifies two different connections. Their local matrices therefore differ
somewhere on the cover. The equality of differential forms is tested on every
coefficient in the exterior basis in each chart.

For the ordinary integral over [0,1] in the question, we use the standard
affine interpolation from the first connection to the second, as in the
construction following Proposition 1.41 of Berline, Getzler and Vergne. The
integrand is the trace of (A₂ - A₁) exp(-F_s), with curvature dA + A ∧ A.
The order of the endpoints gives the sign of the Chern character difference
displayed in the question.
[Background on Differential Geometry](https://doi.org/10.1007/978-3-642-58088-8_2)

The question puts the first copy of E in even degree, as indicated by
ch(𝔸₀) = ch(∇₁) - ch(∇₂). For its family
𝔸_t = diag(∇₁, ∇₂) + sqrt(t) D, with D exchanging the copies, Chapter 9
takes α(t) = Str((D / (2 sqrt(t))) exp(-𝔸_t²)) for t > 0. The scalar
curvature term t · id contributes exp(-t). In the remaining curvature
write B = sqrt(t) (A₁ - A₂). The off-diagonal blocks are B and -B in the
graded product. Representing the curvature on forms of even total parity and
conjugating by diag(1,-1) gives the ordinary block matrix Q, with both
off-diagonal blocks equal to B. In these coordinates, inserting D and
taking the supertrace gives the trace of the sum of the two off-diagonal
blocks of exp(-Q). The two exponentials of positive-form-degree matrices
are finite Taylor sums through degree dim X in the matrix power. The
integral over t > 0 is the improper integral from the question, taken
coefficientwise.
[The Index Bundle, Theorem 9.7 and equation (9.2)](https://doi.org/10.1007/978-3-642-58088-8_10)

Numerical controls used the exterior product in coordinates and compared the
two integrals by composite Simpson quadrature, using u = sqrt(t) for the
second integral and integrating in u up to 10. In dimension one, on a line
bundle with A₁ - A₂ = dx₀, both degree-one coefficients were about -1.
In dimension seven and rank five, we used at the origin
A₁ - A₂ = E₀₁ dx₀ + E₁₂ dx₁ + E₂₃ dx₂ and
F₁ = F₂ = E₃₄ dx₃ ∧ dx₄ + E₄₀ dx₅ ∧ dx₆, where Eᵢⱼ are matrix units.
These data arise on a trivial bundle with A₂(0) = 0 and affine connection
coefficients whose exterior derivatives are F₂ and F₁ - A₁(0)²,
respectively for A₂ and A₁. The top-degree coefficients were about
-0.05555556 and -0.04166667. In both cases we also compared integrand
values from the signed graded product and the displayed block formula.
-/

namespace OMA.S_mo_296120

open Bundle MeasureTheory
open scoped Manifold ContDiff Interval Matrix.Norms.Elementwise

universe u v w z

abbrev Coordinates (n : ℕ) := Fin n → ℝ

section Geometry

variable {n r : ℕ} {K : Type u} [RCLike K]
variable {X : Type v} [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
variable {E : X → Type w} [TopologicalSpace (TotalSpace (Fin r → K) E)]
variable [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module K (E x)]
variable [FiberBundle (Fin r → K) E] [VectorBundle K (Fin r → K) E]

structure BundleChart (n r : ℕ) (K : Type u) [RCLike K]
    (X : Type v) [TopologicalSpace X] [ChartedSpace (Coordinates n) X]
    (E : X → Type w) [TopologicalSpace (TotalSpace (Fin r → K) E)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module K (E x)]
    [FiberBundle (Fin r → K) E] where
  base : OpenPartialHomeomorph X (Coordinates n)
  base_mem : base ∈ atlas (Coordinates n) X
  frame : Trivialization (Fin r → K) (π (Fin r → K) E)
  frame_mem : MemTrivializationAtlas frame

def BundleChart.domain (c : BundleChart n r K X E) : Set (Coordinates n) :=
  c.base.target ∩ c.base.symm ⁻¹' c.frame.baseSet

noncomputable def BundleChart.frameChange (c d : BundleChart n r K X E)
    (y : Coordinates n) : Matrix (Fin r) (Fin r) K :=
  letI := c.frame_mem
  letI := d.frame_mem
  LinearMap.toMatrix (Pi.basisFun K (Fin r)) (Pi.basisFun K (Fin r))
    (c.frame.coordChangeL K d.frame (c.base.symm y)).toLinearEquiv.toLinearMap

abbrev ConnectionMatrix (n r : ℕ) (K : Type u) [RCLike K] :=
  Coordinates n → Fin n → Matrix (Fin r) (Fin r) K

noncomputable def ConnectionMatrix.eval (A : ConnectionMatrix n r K)
    (y v : Coordinates n) : Matrix (Fin r) (Fin r) K :=
  ∑ j : Fin n, v j • A y j

structure Connection {J : Type z} (charts : J → BundleChart n r K X E) where
  matrix : J → ConnectionMatrix n r K
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun y ↦ matrix i y j) (charts i).domain
  compatible : ∀ i j y, y ∈ (charts i).domain →
    (charts i).base.symm y ∈ (charts j).base.source ∩ (charts j).frame.baseSet →
    ∀ v : Coordinates n,
      let change := (charts j).base ∘ (charts i).base.symm
      let G := (charts i).frameChange (charts j)
      (matrix j).eval (change y) (fderiv ℝ change y v) * G y + fderiv ℝ G y v =
        G y * (matrix i).eval y v

end Geometry

section Forms

variable {n r : ℕ} {K : Type u} [RCLike K]

abbrev Forms (n : ℕ) (K : Type u) [RCLike K] :=
  ExteriorAlgebra K (Fin n → K)

abbrev MatrixForms (n r : ℕ) (K : Type u) [RCLike K] :=
  Matrix (Fin r) (Fin r) (Forms n K)

noncomputable def dx (i : Fin n) : Forms n K :=
  ExteriorAlgebra.ι K (Pi.basisFun K (Fin n) i)

noncomputable def evec (i : Fin n) : Coordinates n :=
  Pi.basisFun ℝ (Fin n) i

noncomputable def oneForm (A : ConnectionMatrix n r K) (y : Coordinates n) :
    MatrixForms n r K :=
  fun a b ↦ ∑ i : Fin n, A y i a b • dx i

noncomputable def curvature (A : ConnectionMatrix n r K) (y : Coordinates n) :
    MatrixForms n r K :=
  (Matrix.of fun a b ↦ ∑ i : Fin n, ∑ j : Fin n,
      fderiv ℝ (fun x ↦ A x j a b) y (evec i) • (dx i * dx j)) +
    oneForm A y * oneForm A y

noncomputable def coefficient (S : Finset (Fin n)) (form : Forms n K) : K :=
  (Pi.basisFun K (Fin n)).ExteriorAlgebra.repr form S

noncomputable def expNeg {R : Type*} [Ring R] [Module K R] (n : ℕ) (F : R) : R :=
  ∑ j ∈ Finset.range (n + 1), ((j.factorial : K)⁻¹) • (-F) ^ j

noncomputable def ordinaryTransgression (A₁ A₂ : ConnectionMatrix n r K)
    (y : Coordinates n) (S : Finset (Fin n)) : K :=
  ∫ s : ℝ in (0 : ℝ)..1,
    let A := fun x ↦ (1 - s) • A₁ x + s • A₂ x
    coefficient S (Matrix.trace
      ((oneForm A₂ y - oneForm A₁ y) * expNeg (K := K) n (curvature A y)))

noncomputable def superTransgression (A₁ A₂ : ConnectionMatrix n r K)
    (y : Coordinates n) (S : Finset (Fin n)) : K :=
  ∫ t : ℝ in Set.Ioi 0,
    let B := (RCLike.ofReal (K := K) (Real.sqrt t)) • (oneForm A₁ y - oneForm A₂ y)
    let Q : Matrix (Fin 2) (Fin 2) (MatrixForms n r K) :=
      !![curvature A₁ y, B; B, curvature A₂ y]
    let e := expNeg (K := K) n Q
    (Real.exp (-t) / (2 * Real.sqrt t)) •
      coefficient S (Matrix.trace (e 0 1 + e 1 0))

end Forms

theorem main : ∀ {n r : ℕ} {K : Type u} [RCLike K]
    (X : Type v) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Coordinates n) X] [IsManifold (𝓘(ℝ, Coordinates n)) ∞ X]
    (E : X → Type w) [TopologicalSpace (TotalSpace (Fin r → K) E)]
    [∀ x, TopologicalSpace (E x)] [∀ x, AddCommGroup (E x)] [∀ x, Module K (E x)]
    [FiberBundle (Fin r → K) E] [VectorBundle K (Fin r → K) E]
    {J : Type z} (charts : J → BundleChart n r K X E)
    (cover : ∀ x : X, ∃ i, x ∈ (charts i).base.source ∩ (charts i).frame.baseSet)
    (smoothFrames : ∀ i j, ContDiffOn ℝ ∞ ((charts i).frameChange (charts j))
      ((charts i).domain ∩
        (charts i).base.symm ⁻¹' ((charts j).base.source ∩ (charts j).frame.baseSet)))
    (conn₁ conn₂ : Connection charts)
    (different : ∃ i y, y ∈ (charts i).domain ∧ conn₁.matrix i y ≠ conn₂.matrix i y),
    ∀ i y, y ∈ (charts i).domain → ∀ S,
      ordinaryTransgression (conn₁.matrix i) (conn₂.matrix i) y S =
        superTransgression (conn₁.matrix i) (conn₂.matrix i) y S := by
  sorry

end OMA.S_mo_296120
