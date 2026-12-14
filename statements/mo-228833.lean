import Mathlib

/-!
# Does conforming surface FEM impose cancellation of conormal fluxes?

Source: https://mathoverflow.net/questions/228833
Credit: Yamamoto (problem)

Take the boundary of the square bipyramid with equatorial vertices
(±1,±1,0) in cyclic order and poles (0,0,±√3). Each of its eight faces
has orthonormal planar coordinates with corners (0,2), (-1,0), (1,0).
The altitude is 2 by Pythagoras. The four upper and four lower faces
share the same equatorial edges. Consecutive faces on each cap share
the edge from their common equatorial vertex to the pole.

A continuous P1 function is specified freely by its six nodal values.
On each triangle the affine interpolant is unique, and its restriction
to an edge is the linear interpolation of the two shared values.
We ask for an actual unforced semidiscrete heat flow, using exact mass
integration. Both the global weak boundary sum and the paired edge
flux are tested. A single such mesh suffices to refute necessity.
-/

namespace OMA.S_mo_228833
noncomputable section

structure Field where
  north : ℝ
  south : ℝ
  rim : Fin 4 → ℝ

structure Face where
  top : ℝ
  left : ℝ
  right : ℝ

def cap (p : ℝ) (w : Field) (i : Fin 4) : Face :=
  ⟨p, w.rim i, w.rim (i + 1)⟩

def dx (f : Face) := (f.right - f.left) / 2
def dy (f : Face) := (2 * f.top - f.left - f.right) / 4

def val (f : Face) (x y : ℝ) :=
  (f.left + f.right) / 2 + dx f * x + dy f * y

def areaInt (g : ℝ → ℝ → ℝ) :=
  ∫ y in (0 : ℝ)..2, ∫ x in (y/2 - 1)..(1 - y/2), g x y

def mass (u w : Face) := areaInt fun x y => val u x y * val w x y
def energy (u w : Face) := areaInt fun _ _ => dx u * dx w + dy u * dy w

/-- Outward conormals multiplied by edge speeds. The base runs left to
right and both sides run from the rim to the pole in unit time. -/
def baseFlux (u : Face) := -2 * dy u
def leftFlux (u : Face) := -2 * dx u + dy u
def rightFlux (u : Face) := 2 * dx u + dy u

def boundaryTerm (u w : Face) :=
  (∫ s in (0 : ℝ)..1, val w (2*s-1) 0 * baseFlux u) +
  (∫ s in (0 : ℝ)..1, val w (s-1) (2*s) * leftFlux u) +
  (∫ s in (0 : ℝ)..1, val w (1-s) (2*s) * rightFlux u)

def assemble (B : Face → Face → ℝ) (u w : Field) :=
  ∑ i : Fin 4, (B (cap u.north u i) (cap w.north w i) +
    B (cap u.south u i) (cap w.south w i))

def heat (u : ℝ → Field) : Prop :=
  ∀ (w : Field) (t : ℝ), HasDerivAt (fun r => assemble mass (u r) w)
    (-assemble energy (u t) w) t

theorem main :
    (∀ f : Face, val f 0 2 = f.top ∧ val f (-1) 0 = f.left ∧ val f 1 0 = f.right ∧
      ∀ x y : ℝ, HasDerivAt (fun z => val f z y) (dx f) x ∧
        HasDerivAt (val f x) (dy f) y) ∧
    (∀ (w : Field) (p s : ℝ) (i : Fin 4),
      val (cap p w i) (1-s) (2*s) = val (cap p w (i+1)) (s-1) (2*s) ∧
      val (cap w.north w i) (2*s-1) 0 = val (cap w.south w i) (2*s-1) 0) ∧
    (∀ u w : Face, boundaryTerm u w = energy u w) ∧
    ∃ u : ℝ → Field, heat u ∧ ∀ t : ℝ,
      assemble boundaryTerm (u t) (u t) > 0 ∧
      ∀ i : Fin 4, rightFlux (cap (u t).north (u t) i) +
        leftFlux (cap (u t).north (u t) (i + 1)) ≠ 0 := by
  sorry

end
end OMA.S_mo_228833
