import Mathlib

namespace OMA.S_mo_412100

open Set MeasureTheory
open scoped BigOperators ComplexOrder ContDiff Matrix.Norms.Elementwise

universe u

abbrev ComplexCoordinates (n : ℕ) := Fin n → ℂ

structure ComplexAtlas (n k : ℕ) (X : Type u) [TopologicalSpace X] where
  chart : Fin k → OpenPartialHomeomorph X (ComplexCoordinates n)
  covers : ∀ x : X, ∃ i, x ∈ (chart i).source
  holomorphic : ∀ i j, DifferentiableOn ℂ ((chart j) ∘ (chart i).symm)
    ((chart i).target ∩ (chart i).symm ⁻¹' (chart j).source)

abbrev RealTwoForm (n : ℕ) :=
  ContinuousAlternatingMap ℝ (ComplexCoordinates n) ℝ (Fin 2)

structure KahlerForm {n k : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n k X) where
  form : Fin k → ComplexCoordinates n → RealTwoForm n
  smooth : ∀ i, ContDiffOn ℝ ∞ (form i) (A.chart i).target
  compatible : ∀ i j x, x ∈ (A.chart i).target → (A.chart i).symm x ∈ (A.chart j).source →
    ∀ v : Fin 2 → ComplexCoordinates n,
      let transition := (A.chart j) ∘ (A.chart i).symm
      form i x v = form j (transition x) (fun a => fderiv ℝ transition x (v a))
  closed : ∀ i x, x ∈ (A.chart i).target → extDeriv (form i) x = 0
  invariant : ∀ i x, x ∈ (A.chart i).target → ∀ v : Fin 2 → ComplexCoordinates n,
    form i x (fun a => Complex.I • v a) = form i x v
  positive : ∀ i x, x ∈ (A.chart i).target → ∀ v : ComplexCoordinates n, v ≠ 0 →
    0 < form i x ![v, Complex.I • v]

abbrev FrameMatrix (r : ℕ) := Matrix (Fin r) (Fin r) ℂ

structure BundleCover {n k : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n k X) (m : ℕ) where
  opens : Fin m → Set X
  isOpen_opens : ∀ i, IsOpen (opens i)
  covers : ∀ x : X, ∃ i, x ∈ opens i
  parent : Fin m → Fin k
  subordinate : ∀ i, opens i ⊆ (A.chart (parent i)).source

abbrev BundleCover.chart {n k m : ℕ} {X : Type u} [TopologicalSpace X]
    {A : ComplexAtlas n k X} (U : BundleCover A m) (i : Fin m) :=
  A.chart (U.parent i)

def BundleCover.overlap {n k m : ℕ} {X : Type u} [TopologicalSpace X]
    {A : ComplexAtlas n k X} (U : BundleCover A m) (i j : Fin m) :
    Set (ComplexCoordinates n) :=
  (U.chart i).target ∩ (U.chart i).symm ⁻¹' (U.opens i ∩ U.opens j)

structure HermitianBundle {n k : ℕ} {X : Type u} [TopologicalSpace X]
    (A : ComplexAtlas n k X) (r m : ℕ) where
  cover : BundleCover A m
  changeFrame : Fin m → Fin m → ComplexCoordinates n → FrameMatrix r
  holomorphic : ∀ i j, DifferentiableOn ℂ (changeFrame i j) (cover.overlap i j)
  identity : ∀ i x, x ∈ cover.opens i → changeFrame i i (cover.chart i x) = 1
  cocycle : ∀ i j l x, x ∈ cover.opens i → x ∈ cover.opens j → x ∈ cover.opens l →
    changeFrame j l (cover.chart j x) * changeFrame i j (cover.chart i x) =
      changeFrame i l (cover.chart i x)
  metric : Fin m → ComplexCoordinates n → FrameMatrix r
  smooth : ∀ i, ContDiffOn ℝ ∞ (metric i) (cover.overlap i i)
  positive : ∀ i z, z ∈ cover.overlap i i → (metric i z).PosDef
  compatible : ∀ i j x, x ∈ cover.opens i → x ∈ cover.opens j →
    let g := changeFrame i j (cover.chart i x)
    metric i (cover.chart i x) = g.conjTranspose * metric j (cover.chart j x) * g

/-- The matrix of the Chern connection in a holomorphic frame, evaluated on a real vector. -/
noncomputable def chernConnection {n r : ℕ} (H : ComplexCoordinates n → FrameMatrix r)
    (z v : ComplexCoordinates n) : FrameMatrix r :=
  (H z)⁻¹ * ((2 : ℂ)⁻¹ • (fderiv ℝ H z v - Complex.I • fderiv ℝ H z (Complex.I • v)))

/-- The Chern curvature in a holomorphic frame, with exterior product using matrix multiplication. -/
noncomputable def chernCurvature {n r : ℕ} (H : ComplexCoordinates n → FrameMatrix r)
    (z v w : ComplexCoordinates n) : FrameMatrix r :=
  let θ := chernConnection H
  fderiv ℝ (fun y => θ y w) z v - fderiv ℝ (fun y => θ y v) z w
    + θ z v * θ z w - θ z w * θ z v

/-- Real coordinates ordered as real part, imaginary part, for each complex coordinate. -/
def complexOfRealCoordinates {n : ℕ} (x : Fin (2 * n) → ℝ) : ComplexCoordinates n :=
  fun j => ⟨x ⟨2 * j.val, by omega⟩, x ⟨2 * j.val + 1, by omega⟩⟩

noncomputable def realCoordinateVector {n : ℕ} (a : Fin (2 * n)) : ComplexCoordinates n :=
  complexOfRealCoordinates (Pi.single a 1)

def firstOfPair {n : ℕ} (a : Fin n) : Fin (2 * n) :=
  ⟨2 * a.val, by omega⟩

def secondOfPair {n : ℕ} (a : Fin n) : Fin (2 * n) :=
  ⟨2 * a.val + 1, by omega⟩

/-- Evaluate the top form on the positive real coordinate basis. -/
noncomputable def traceWedgeCoefficient {n r : ℕ} (hn : 2 ≤ n)
    (kahler : RealTwoForm n) (F : ComplexCoordinates n → ComplexCoordinates n → FrameMatrix r) : ℝ :=
  (∑ σ : Equiv.Perm (Fin (2 * n)),
    let v := fun a => realCoordinateVector (σ (firstOfPair a))
    let w := fun a => realCoordinateVector (σ (secondOfPair a))
    let first : Fin n := ⟨0, by omega⟩
    let second : Fin n := ⟨1, by omega⟩
    (↑(Equiv.Perm.sign σ : ℤ) : ℝ) *
      (Matrix.trace (F (v first) (w first) * F (v second) (w second))).re *
      ∏ a : Fin n, if 2 ≤ a.val then kahler ![v a, w a] else 1) / (2 : ℝ) ^ n

/-- Integrate using the first chart of the bundle cover containing each point. -/
noncomputable def curvatureIntegral {n k r m : ℕ} {X : Type u} [TopologicalSpace X]
    {A : ComplexAtlas n k X} (hn : 2 ≤ n) (kahler : KahlerForm A)
    (E : HermitianBundle A r m) : ℝ :=
  ∑ i : Fin m,
    let U := E.cover
    let chart := U.chart i
    let piece : Set (ComplexCoordinates n) :=
      chart.target ∩ chart.symm ⁻¹' {x | x ∈ U.opens i ∧ ∀ j < i, x ∉ U.opens j}
    ∫ x in complexOfRealCoordinates ⁻¹' piece,
      traceWedgeCoefficient hn (kahler.form (U.parent i) (complexOfRealCoordinates x))
        (chernCurvature (E.metric i) (complexOfRealCoordinates x))

/--
BinAcker, https://mathoverflow.net/questions/412100

Does the integral of the trace of the squared Chern curvature wedged with the
Kähler form to the power n − 2 have an a priori sign? For a fixed compact Kähler
base, ask for one sign in {negative, zero, positive} that works for every
holomorphic Hermitian bundle. This reads a priori as independent of the bundle,
as in https://mathoverflow.net/a/412295.

The first sentence gives a compact Hausdorff complex manifold of complex
dimension n and a finite-rank holomorphic vector bundle with a smooth positive
Hermitian metric. Compactness allows finite atlases and a finite refinement on
which the bundle has holomorphic frames. Frame changes send coordinates in
frame i to coordinates in frame j. The metric has matrix H in the convention
h(v,w) = v†Hw. The Kähler form is the smooth closed real J-invariant two-form
with ω(v,Jv) positive on nonzero real tangent vectors, where J is multiplication
by i. The first displayed integral requires n ≥ 2.

The sentence defining F_h gives the Chern connection of h. Its matrix in a
holomorphic frame is H⁻¹ ∂H and its curvature is dθ + θ ∧ θ. The first display
uses matrix composition in the wedge square, the ordinary trace, and ordinary
wedge powers. Each two-form contributes a factor of 2 to the denominator of
full alternation, with the 2-form to the zeroth power interpreted as 1.
The traced square is real because curvature is skew-Hermitian relative to h.
The integral uses the complex orientation, with real and imaginary parts
interleaved, and ordinary Lebesgue integration in disjoint measurable chart
pieces. The formula uses the unnormalized curvature F_h.

Not stated here: the separately displayed surface question, which is the n = 2
instance of the first display.

Controls. Enumerated the signed permutation sum on rank-one curvature
F = 2i(dx₁ ∧ dy₁ + b dx₂ ∧ dy₂) with the standard coordinate Kähler form.
For b = −1, 0, 1 the coefficients in dimensions 2 and 3 were 8, 0, −8,
and in dimension 4 they were 16, 0, −16, matching direct wedge expansion.
On the product of two complex projective lines, midpoint quadrature in the
affine charts for product line metrics of degrees (1,b) gave approximately
78.956835, 0, −78.956835, agreeing with the integrals −8π²b.
-/
theorem main : ∀ (n : ℕ) (hn : 2 ≤ n) (X : Type u) [TopologicalSpace X] [T2Space X]
    [CompactSpace X] (k : ℕ) (A : ComplexAtlas n k X) (kahler : KahlerForm A),
    ∃ s : SignType, ∀ (r m : ℕ) (E : HermitianBundle A r m),
      SignType.sign (curvatureIntegral hn kahler E) = s := by
  sorry

end OMA.S_mo_412100
