import Mathlib

namespace OMA.S_mo_282226

open scoped Manifold ContDiff

structure GoodCover (M ι : Type*) [TopologicalSpace M] where
  U : ι → Set M
  isOpen_U : ∀ i, IsOpen (U i)
  covers : ∀ x : M, ∃ i, x ∈ U i
  contractible_intersection : ∀ s : Finset ι, s.Nonempty →
    (∃ x : M, ∀ i ∈ s, x ∈ U i) →
    ContractibleSpace {x : M // ∀ i ∈ s, x ∈ U i}

abbrev PairCochain {M ι : Type*} (U : ι → Set M) :=
  (i j : ι) → ↥(U i ∩ U j) → ℝ

abbrev TripleCochain {M ι : Type*} (U : ι → Set M) :=
  (i j k : ι) → ↥((U i ∩ U j) ∩ U k) → ℝ

def cechCoboundary {M ι : Type*} {U : ι → Set M}
    (a : PairCochain U) : TripleCochain U :=
  fun i j k x =>
    a j k ⟨x, x.property.1.2, x.property.2⟩ -
    a i k ⟨x, x.property.1.1, x.property.2⟩ +
    a i j ⟨x, x.property.1⟩

noncomputable def connectingCocycle {M ι : Type*} {U : ι → Set M}
    (φ : PairCochain U) : TripleCochain U :=
  cechCoboundary φ

noncomputable def bottTuEulerCocycle {M ι : Type*} {U : ι → Set M}
    (φ : PairCochain U) : TripleCochain U :=
  fun i j k x => cechCoboundary φ i j k x / (2 * Real.pi)

def sameCechClass {M ι : Type*} [TopologicalSpace M] {U : ι → Set M}
    (c e : TripleCochain U) : Prop :=
  ∃ a : PairCochain U, (∀ i j, IsLocallyConstant (a i j)) ∧
    ∀ i j k x, c i j k x - e i j k x = cechCoboundary a i j k x

/--
Asvin, https://mathoverflow.net/questions/282226

Does the connecting class of the angle transitions, mapped to real cohomology
by the literal inclusion of the lattice into the reals, equal the Bott–Tu
Euler class of the plane bundle?

The question describes rotation angles on a trivializing cover and allows
their sums around cycles to differ by multiples of 2π. Accordingly, smooth
real lifts on double intersections with this period condition describe the
oriented Euclidean rank-two bundle by gluing with rotations modulo 2π.
Orientation and a fiber metric are implicit in the rotation description and
in Bott–Tu §6. A good trivializing refinement computes the cohomology for
every such bundle. Each smooth lift is written as the restriction of a total
function smooth on its overlap. The manifold is finite-dimensional, smooth,
Hausdorff and second countable, as in the cited construction.

The displayed connecting map has a degree typo. The angle transitions
are a Čech 1-cocycle modulo the lattice, and lifting then taking the
Čech coboundary gives a degree-two lattice cocycle. The next paragraph
specifies inclusion into ℝ, so its values are retained as real numbers.
Under the Čech–de Rham comparison, Bott–Tu §11, p. 120 computes the Euler
class of §6 by the normalized coboundary.
https://www.math.auckland.ac.nz/~hekmati/Books/BottTu.pdf#page=68
Its angle is θβ − θα in (6.34),
and §11 takes minus the coboundary of that angle divided by 2π. The question
uses θα − θβ, so in its convention the Euler cocycle has plus sign.
The proposed equality is expressed in real Čech cohomology on the good
cover by asking if the difference is a locally constant coboundary.

Controls. On the boundary-of-a-tetrahedron nerve for a sphere cover, I
checked the oriented face sums numerically for integer cocycles with
pairings 0, 1 and 2. Literal inclusion gives 0, approximately 6.283 and
12.566, while Euler normalization gives 0, 1 and 2. An edge coboundary
paired to zero in the same check.
The pairing 2 is the Euler number of the tangent bundle of the oriented
2-sphere in Bott–Tu Example 11.18.

Not stated here: the suggested Thom-class proof and the separate question
about constructing a global angular form.
-/
theorem main : ∀ {n : ℕ}
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞ M]
    (cover : GoodCover M ι) (angle : ι → ι → M → ℝ)
    (smooth_angle : ∀ i j,
      ContMDiffOn (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)))
        (modelWithCornersSelf ℝ ℝ) ∞ (angle i j) (cover.U i ∩ cover.U j))
    (period : ∀ i j k (x : ↥((cover.U i ∩ cover.U j) ∩ cover.U k)),
      ∃ m : ℤ, angle j k x - angle i k x + angle i j x =
        (2 * Real.pi) * (m : ℝ)),
    let φ : PairCochain cover.U := fun i j x => angle i j x
    sameCechClass (connectingCocycle φ) (bottTuEulerCocycle φ) := by
  sorry

end OMA.S_mo_282226
