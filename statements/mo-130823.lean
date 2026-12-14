import Mathlib

/-!
# Pavings and quadratic forms

https://mathoverflow.net/questions/130823

A finite-box criterion for periodic integral pavings. For a proposed positive
quadratic form, the box radius is obtained from a coercivity bound and the
heights of the coordinate vectors. The anchored cells can then be found by
enumerating contact subsets of the box and solving finite linear systems for
the supporting slopes. The coercivity certificate consists of one positive
semidefiniteness condition per coordinate, obtained by subtracting the
corresponding coordinate square times the positive coefficient.
-/

namespace OMA.S_mo_130823

abbrev Lattice (r : ℕ) := Fin r → ℤ
abbrev Space (r : ℕ) := Fin r → ℝ
abbrev Form (r : ℕ) := Space r →ₗ[ℝ] Space r →ₗ[ℝ] ℝ

def latticePoint {r : ℕ} (z : Lattice r) : Space r := fun i => (z i : ℝ)

def height {r : ℕ} (B : Form r) (x : Space r) : ℝ := B x x

def PositiveSymmetric {r : ℕ} (B : Form r) : Prop :=
  (∀ x y, B x y = B y x) ∧ ∀ x ≠ 0, 0 < height B x

def liftedHull {r : ℕ} (B : Form r) : Set (Space r × ℝ) :=
  convexHull ℝ (Set.range fun z : Lattice r =>
    (latticePoint z, height B (latticePoint z)))

/-- The nonempty cells are projections of faces supported from below by affine graphs. -/
def lowerCells {r : ℕ} (B : Form r) : Set (Set (Space r)) :=
  {P | P.Nonempty ∧
    ∃ (a : Space r →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ p ∈ liftedHull B, a p.1 + b ≤ p.2) ∧
      P = Prod.fst '' {p ∈ liftedHull B | a p.1 + b = p.2}}

def anchored {r : ℕ} (paving : Set (Set (Space r))) : Set (Set (Space r)) :=
  {P ∈ paving | 0 ∈ P}

def unitVector {r : ℕ} (i : Fin r) : Space r := Pi.single i 1

noncomputable def latticeBox (r R : ℕ) : Finset (Lattice r) :=
  Fintype.piFinset fun _ => Finset.Icc (-(R : ℤ)) (R : ℤ)

/-- The contact hulls obtained by supporting the sampled lift at the origin. -/
def boxCells {r : ℕ} (B : Form r) (R : ℕ) : Set (Set (Space r)) :=
  {P | ∃ a : Space r →ₗ[ℝ] ℝ,
    (∀ z ∈ latticeBox r R, a (latticePoint z) ≤ height B (latticePoint z)) ∧
    P = convexHull ℝ (latticePoint ''
      {z | z ∈ latticeBox r R ∧ a (latticePoint z) = height B (latticePoint z)})}

/-- Integrality and translation invariance suffice for the criterion. Removing the empty
cell makes it independent of the convention on empty faces. -/
theorem main :
    ∀ (r : ℕ) (paving : Set (Set (Space r))),
      (∀ P ∈ paving, ∃ V : Finset (Lattice r),
        P = convexHull ℝ (latticePoint '' (V : Set (Lattice r)))) →
      (∀ (z : Lattice r) (P : Set (Space r)),
        (fun x => x + latticePoint z) '' P ∈ paving ↔ P ∈ paving) →
      ((∃ B : Form r, PositiveSymmetric B ∧ paving \ {∅} = lowerCells B) ↔
        ∃ (B : Form r) (m : ℝ) (R : ℕ),
          PositiveSymmetric B ∧ 0 < m ∧
          (∀ (i : Fin r) (x : Space r), m * (x i) ^ 2 ≤ height B x) ∧
          1 ≤ R ∧ (∑ i : Fin r, height B (unitVector i)) ≤ m * R ∧
          anchored paving = boxCells B R) := by
  sorry

end OMA.S_mo_130823
