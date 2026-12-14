import Mathlib

/-!
# Partitioning the Projective Plane

Source: https://mathoverflow.net/questions/140413 (Jon Noel, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Throughout this post, by projective plane I mean the set of all lines through the
origin in `ℝ³`.

Definition: Say that a subset `S` of the projective plane is octahedral if all lines in `S`
pass through the closure of two opposite faces of a regular octahedron centered at the origin.

Definition: Say that a subset `S` of the projective plane is weakly octahedral if every set
`S' ⊆ S` such that `|S'| = 3` is octahedral.

Equivalent Definition: Say that a subset `S` of the projective plane is weakly octahedral if
for any three lines in `S` and any three vectors `x, y` and `z` which span these lines, we have
`⟨x, y⟩ · ⟨x, z⟩ · ⟨y, z⟩ ≥ 0`.

Question: Suppose that the projective plane can be partitioned into four sets, say
`S_1, S_2, S_3` and `S_4` such that each set `S_i` is weakly octahedral. Then is it necessarily
true that each `S_i` is octahedral?"

`main` states the positive answer.

Reading choices, where the source leaves something implicit:
* The projective plane is the projectivization of the Euclidean space `ℝ³`.
* A regular octahedron centered at the origin has vertices `± r e_1, ± r e_2, ± r e_3` for an
  orthonormal basis `e_1, e_2, e_3` and some `r > 0`, and its pairs of opposite faces are
  `± conv(ε_1 r e_1, ε_2 r e_2, ε_3 r e_3)` for signs `ε_i`. A line through the origin meets
  such a pair of (closed) faces exactly when it is spanned by a vector `v` with
  `ε_i ⟨e_i, v⟩ ≥ 0` for all `i`. Replacing `e_i` by `ε_i e_i`, a set is octahedral when for
  some orthonormal basis every line of the set is spanned by a vector with nonnegative
  coordinates.
* "Weakly octahedral" is the first definition of the source (every three-element subset is
  octahedral).
* A partition into four sets is given by four pairwise disjoint sets that cover the plane.

Status (not part of the statement): no answer was posted. The author also posted the problem
to the Open Problem Garden, "as the answer seems to be unknown", and gives an example of a
weakly octahedral set that is believed not to be octahedral (the lines at angle less than
`π/4` from a fixed vector).
-/

namespace OMA.S_mo_140413

open scoped LinearAlgebra.Projectivization

/-- Euclidean space `ℝ³`. -/
abbrev V : Type := EuclideanSpace ℝ (Fin 3)

/-- A set of lines through the origin is octahedral: for some orthonormal basis, every line of
the set is spanned by a vector whose three coordinates are nonnegative. -/
def IsOctahedral (S : Set (ℙ ℝ V)) : Prop :=
  ∃ e : OrthonormalBasis (Fin 3) ℝ V, ∀ l ∈ S,
    ∃ (v : V) (hv : v ≠ 0), Projectivization.mk ℝ v hv = l ∧ ∀ i, 0 ≤ inner ℝ (e i) v

/-- A set of lines is weakly octahedral: each of its three-element subsets is octahedral. -/
def IsWeaklyOctahedral (S : Set (ℙ ℝ V)) : Prop :=
  ∀ T : Set (ℙ ℝ V), T ⊆ S → T.ncard = 3 → IsOctahedral T

theorem main :
    ∀ S : Fin 4 → Set (ℙ ℝ V),
      (∀ i j, i ≠ j → Disjoint (S i) (S j)) → (⋃ i, S i) = Set.univ →
      (∀ i, IsWeaklyOctahedral (S i)) → ∀ i, IsOctahedral (S i) := by
  sorry

end OMA.S_mo_140413
