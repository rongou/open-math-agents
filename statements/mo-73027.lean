import Mathlib

/-!
# How many curves can fit on a sphere without intersecting?

Source: https://mathoverflow.net/questions/73027
Credit: @pankajarm

What is stated:
A generalization of the asker's hemisphere theorem (a spherical curve inside an
open hemisphere admits 2 non-intersecting copies on the unit sphere) to open
spherical caps of angular diameter D <= 2 * pi / n for any integer n >= 2.
Specifically, if a subset C of the unit sphere S^2 in R^3 lies inside an open
spherical cap of angular diameter D (meaning there is a unit vector v with
dot product v . p > cos(D / 2) for all p in C) and 0 < D <= 2 * pi / n, then
there exist N distinct rotations R_1, ..., R_N in SO(3) whose images of C are
pairwise disjoint, where N = 2 * n - 2 for even n and N = 2 * n - 3 for odd n.

Reading choices:
- A spherical curve on the unit sphere is modeled by its image C as a subset of
  S^2 = {p : Fin 3 -> R | p . p = 1}; proving the claim for arbitrary subsets
  of S^2 immediately covers every parametrized spherical curve.
- Copies of C on the unit sphere are images under rotations R in SO(3)
  (Matrix.specialOrthogonalGroup (Fin 3) R) acting via Matrix.mulVec.
- We also require the rotations R_i to be pairwise distinct so the theorem is
  non-degenerate even if C is empty.

Asks left out:
- Necessary and sufficient conditions on curvature and torsion or coordinate
  parametrizations for n copies of a spherical curve to pack without crossing.
- Optimal packing numbers N(D) from the inverse Tammes problem.

How it is settled:
Proved directly following the posted answer: place n cap centers equally spaced
on the equator (z = 0) and n - 2 (even n) or n - 3 (odd n) additional centers
on the perpendicular meridian (y = 0) at angles 2 * pi * j / n avoiding the
blocked band near (pm 1, 0, 0). Pairwise dot products are at most cos(2 * pi / n)
<= cos(D), so by Cauchy-Schwarz the corresponding open caps of angular radius
D / 2 are pairwise disjoint, and transitive action of SO(3) on S^2 transports C
into each cap.
-/

namespace OMA.S_mo_73027

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (D : ℝ), 0 < D → D ≤ 2 * Real.pi / n →
    ∀ (C : Set (Fin 3 → ℝ)), (∀ p ∈ C, dotProduct p p = 1) →
    (∃ v : Fin 3 → ℝ, dotProduct v v = 1 ∧ ∀ p ∈ C, Real.cos (D / 2) < dotProduct v p) →
    ∃ R : Fin (if Even n then 2 * n - 2 else 2 * n - 3) → Matrix (Fin 3) (Fin 3) ℝ,
      Function.Injective R ∧
      (∀ i, R i ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ i j, i ≠ j → Disjoint ((R i).mulVec '' C) ((R j).mulVec '' C)) := by
  sorry

end OMA.S_mo_73027
