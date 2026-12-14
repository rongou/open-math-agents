import Mathlib

/-!
# Hyperplane separation theorem in ℝⁿ

Source: https://mathoverflow.net/questions/420394

The question (which asks for a constructive proof) states the theorem: if C and D are two closed
convex sets in ℝⁿ that do not intersect, then there is a nonzero vector a with a·c ≥ a·d for all
c ∈ C and d ∈ D. Formalized with ℝⁿ = `Fin n → ℝ` and the dot product; n ≥ 1 is assumed, since ℝ⁰
has no nonzero vector.
-/

namespace OMA.S_mo_420394

theorem main : ∀ (n : ℕ), 0 < n → ∀ C D : Set (Fin n → ℝ), IsClosed C → IsClosed D →
    Convex ℝ C → Convex ℝ D → Disjoint C D →
    ∃ a : Fin n → ℝ, a ≠ 0 ∧ ∀ c ∈ C, ∀ d ∈ D, dotProduct a d ≤ dotProduct a c := by
  sorry

end OMA.S_mo_420394
