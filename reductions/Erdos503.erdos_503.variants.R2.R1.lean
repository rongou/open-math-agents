import FormalConjectures.ErdosProblems.«503»

open scoped EuclideanGeometry

/-!
# Reduction of the isosceles-set bound (Erdős Problem 503, variant R2)

`Erdos503.erdos_503.variants.R2` says that the largest cardinality of an isosceles set in the
plane is `6`, stated as `IsGreatest` of the set of cardinalities. A greatest element has two
halves: a set of cardinality `6` that is isosceles, and the statement that no isosceles set is
larger. The first is an explicit construction; the second is the extremal argument. Neither
implies the other. The scoped notation `ℝ²` of `EuclideanGeometry` is the plane, as in the upstream file.
-/

namespace OMA.R_Erdos503_erdos_503_variants_R2_R1

/-- Attainment: some isosceles set in the plane has six points. -/
def H1 : Prop := (6 : ℕ) ∈ {(A.ncard) | (A : Set ℝ²) (hA : A.IsIsosceles)}

/-- The extremal bound: no isosceles set in the plane has more than six points. -/
def H2 : Prop :=
  ∀ k : ℕ, k ∈ {(A.ncard) | (A : Set ℝ²) (hA : A.IsIsosceles)} → k ≤ 6

theorem main : H1 → H2 → type_of% @Erdos503.erdos_503.variants.R2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_Erdos503_erdos_503_variants_R2_R1
