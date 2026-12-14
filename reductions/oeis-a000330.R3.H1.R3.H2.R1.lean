import OMAReductions.R_oeis_a000330_R3_H1_R3

namespace OMA.R_oeis_a000330_R3_H1_R3_H2_R1

open OMA.S_oeis_a000330

/-- Congruence solvability for every positive modulus and an explicit family
of integers with exact representations. -/
def H1 : Prop :=
  (∀ (z : ℤ) (m : ℕ), 0 < m → ∃ a b c : ℤ,
    (m : ℤ) ∣ generalizedPolygonalPyramidal 4 (6*a) + generalizedPolygonalPyramidal 4 (6*b) +
      generalizedPolygonalPyramidal 4 (6*c) - z) ∧
  (∀ u v : ℤ, ∃ a b c : ℤ,
    u*v*(u+v+1) = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b +
      generalizedPolygonalPyramidal 4 c)

/-- The remaining local-to-global implication outside the represented family. -/
def H2 : Prop := ∀ z : ℤ, 16384 < z →
  (∀ u v : ℤ, z ≠ u*v*(u+v+1)) →
  (∀ m : ℕ, 0 < m → ∃ a b c : ℤ,
    (m : ℤ) ∣ generalizedPolygonalPyramidal 4 (6*a) + generalizedPolygonalPyramidal 4 (6*b) +
      generalizedPolygonalPyramidal 4 (6*c) - z) →
  ∃ a b c : ℤ, z = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b +
    generalizedPolygonalPyramidal 4 c

theorem main : H1 → H2 → OMA.R_oeis_a000330_R3_H1_R3.H2 := by
  intro localProof globalFromLocal z hz
  by_cases h : ∃ u v : ℤ, z = u*v*(u+v+1)
  · obtain ⟨u, v, rfl⟩ := h
    exact localProof.2 u v
  · exact globalFromLocal z hz (fun u v he => h ⟨u, v, he⟩) (localProof.1 z)

end OMA.R_oeis_a000330_R3_H1_R3_H2_R1
