import OMAReductions.R_erdos_132_R1

/-!
# The step erdos-132.R1.H1 in three cases

The step asks for two rare distances in every set of at least five points of the plane that has
at most half as many distinct distances as points (the number of points divided by two and
rounded down). Such a set has either exactly half as many distinct distances as points, and
then its number of points is even and at least six (`H1`), or fewer than half as many. In the
second case it has either at least `10 ^ (10 ^ 6)` points (`H2`, which asks nothing about the
number of distinct distances) or fewer (`H3`).
-/

namespace OMA.R_erdos_132_R1_H1_R3

open scoped Classical
open OMA.S_erdos_132 (rareDistances)

/-- Exactly half: a set of at least six points with exactly half as many distinct distances as
points (so the number of points is even) has at least two rare distances. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 6 ≤ A.card →
    2 * (A.offDiag.image (fun p => dist p.1 p.2)).card = A.card →
    2 ≤ (rareDistances A).card

/-- Large sets: a set of at least `10 ^ (10 ^ 6)` points has at least two rare distances. -/
def H2 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 10 ^ (10 ^ 6) ≤ A.card →
    2 ≤ (rareDistances A).card

/-- The rest: a set of at least five and fewer than `10 ^ (10 ^ 6)` points with fewer than half
as many distinct distances as points has at least two rare distances. -/
def H3 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), 5 ≤ A.card → A.card < 10 ^ (10 ^ 6) →
    2 * (A.offDiag.image (fun p => dist p.1 p.2)).card + 1 ≤ A.card →
    2 ≤ (rareDistances A).card

theorem main : H1 → H2 → H3 → OMA.R_erdos_132_R1.H1 := by
  intro h1 h2 h3 A h5 hD
  rcases Nat.lt_or_ge (2 * (A.offDiag.image (fun p => dist p.1 p.2)).card) A.card with hlt | hge
  · rcases Nat.lt_or_ge A.card (10 ^ (10 ^ 6)) with hsmall | hlarge
    · exact h3 A h5 hsmall hlt
    · exact h2 A hlarge
  · exact h1 A (by omega) (by omega)

end OMA.R_erdos_132_R1_H1_R3
