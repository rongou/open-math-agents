import Mathlib

namespace OMA.S_mo_300205

open scoped BigOperators

abbrev LatticePoint (d : ℕ) := Fin d → ℤ

abbrev Character (d : ℕ) := Fin (d + 1) → ℤ

abbrev ComplexCharacterSpace (d : ℕ) := Fin (d + 1) → ℂ

def realPoint {d : ℕ} (v : LatticePoint d) : Fin d → ℝ :=
  fun i => (v i : ℝ)

def heightOne {d : ℕ} (v : LatticePoint d) : Fin (d + 1) → ℤ :=
  Fin.cons 1 v

def latticeHull {d : ℕ} (A : Set (LatticePoint d)) : Set (Fin d → ℝ) :=
  convexHull ℝ (realPoint '' A)

abbrev LatticeSimplex (d : ℕ) := Fin (d + 1) → LatticePoint d

def realAffineValue {d : ℕ} (a : Fin (d + 1) → ℝ) (v : LatticePoint d) : ℝ :=
  ∑ i, a i * (heightOne v i : ℝ)

structure IsRegularSubdivision {d : ℕ} (A : Finset (LatticePoint d))
    (cells : Finset (LatticeSimplex d)) : Prop where
  covers : (⋃ s ∈ cells, latticeHull (Set.range s)) = latticeHull (↑A)
  commonFace : ∀ s ∈ cells, ∀ t ∈ cells,
    latticeHull (Set.range s) ∩ latticeHull (Set.range t) =
      latticeHull (Set.range s ∩ Set.range t)
  unimodular : ∀ s ∈ cells,
    ∃ b : Module.Basis (Fin (d + 1)) ℤ (Fin (d + 1) → ℤ),
      ∀ i, b i = heightOne (s i)
  regular : ∃ h : LatticePoint d → ℝ, ∀ s ∈ cells,
    ∃ a : Fin (d + 1) → ℝ,
      (∀ v ∈ Set.range s, realAffineValue a v = h v) ∧
      (∀ t ∈ cells, ∀ v ∈ Set.range t, v ∉ Set.range s → realAffineValue a v < h v)

def pairing {d : ℕ} (m : Character d) (v : LatticePoint d) : ℤ :=
  ∑ i, m i * heightOne v i

noncomputable def rayEvaluation {d : ℕ} (v : LatticePoint d) :
    ComplexCharacterSpace d →ₗ[ℂ] ℂ :=
  ∑ i, (heightOne v i : ℂ) • LinearMap.proj i

noncomputable def zeroWeightAnnihilator {d : ℕ} (A : Set (LatticePoint d))
    (m : Character d) : Submodule ℂ (ComplexCharacterSpace d) :=
  ⨅ v : {v ∈ A | pairing m v = 0}, LinearMap.ker (rayEvaluation v.val)

noncomputable def differentialWeight {d : ℕ} (A : Set (LatticePoint d))
    (k : ℕ) (m : Character d) : Submodule ℂ (⋀[ℂ]^k (ComplexCharacterSpace d)) := by
  classical
  exact if ∀ v ∈ A, 0 ≤ pairing m v then
    LinearMap.range (exteriorPower.map (n := k) (zeroWeightAnnihilator A m).subtype)
  else ⊥

noncomputable def pushforwardWeight {d : ℕ} (cells : Finset (LatticeSimplex d))
    (k : ℕ) (m : Character d) : Submodule ℂ (⋀[ℂ]^k (ComplexCharacterSpace d)) :=
  ⨅ s : (↑cells : Set (LatticeSimplex d)), differentialWeight (Set.range s.val) k m

/--
MathOverflow question 300205 by algebrachallenged.
https://mathoverflow.net/questions/300205

Question A asks whether the direct image of regular differential k-forms under
the given toric resolution equals the sheaf of reflexive differential k-forms
on the affine toric variety.

The question puts the full-dimensional lattice polytope in ℝⁿ⁻¹ and takes the
cone over its height-one lift. Here d = n − 1, A generates the polytope by convex
hull. The lift is expressed in lattice coordinates, with the first coordinate
identically one on every primitive ray generator of the original cone. This
encodes the Gorenstein condition in the question. The sentence specifying
a toric resolution from a regular subdivision is read as a triangulation by
lattice simplices induced by lower supporting affine functions, using the
convention of Cox–Little–Schenck, Definition 15.2.8. The lattice basis condition
encodes smoothness of each maximal cone. The base is ℂ, following the extension
theorem cited in the question's remarks (https://arxiv.org/abs/1003.2913).
The condition k ≥ 0 is represented by k : ℕ.

The question identifies reflexive forms with forms pushed forward from the smooth
locus. In Danilov's toric description, a character contributes zero unless it is
nonnegative on the cone. Otherwise its coefficient space is the kth exterior
power of the annihilator of the rays on which the character vanishes. Generators
of the polytope can be used for these tests because the zero face is generated
by those generators where the nonnegative pairing vanishes.
See §4 of https://doi.org/10.1070/RM1978v033n02ABEH002305.

The same description
gives ordinary forms on each smooth chart. Restriction to the common torus
identifies the sections over the resolution with the intersection over its
maximal charts, weight by weight. Both direct images in Question A are
quasi-coherent on the affine target, so equality of these graded submodules in
torus differentials is equality of the sheaves there.

Numerical controls used a height-one point, the interval [0,2] split at 1,
and the unit square split along its main diagonal. Exact rational row-space
comparisons matched the base ray-residue conditions against the conditions
from polynomial differentials on all smooth charts in 1,932 cases. The tests
used character coordinates from −3 through 3 and 0 ≤ k ≤ n + 1.

Not stated here: Question B concerns higher direct images, while Question A is
the part about reflexive differentials named in the title.
-/
theorem main : ∀ (d k : ℕ) (A : Finset (LatticePoint d)), A.Nonempty →
    affineSpan ℝ (realPoint '' (↑A : Set (LatticePoint d))) = ⊤ →
    ∀ (cells : Finset (LatticeSimplex d)), IsRegularSubdivision A cells →
    ∀ m : Character d,
    pushforwardWeight cells k m = differentialWeight (↑A) k m := by
  sorry

end OMA.S_mo_300205
