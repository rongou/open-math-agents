import Mathlib

/-!
# Pointwise orthogonal parametrizations of a sphere

Source: https://mathoverflow.net/questions/122200 (ppyang)

The question leaves the common domain as a subset of the Euclidean space of dimension n - 1.
We quantify over that subset and give it the subspace topology. Each map is continuous and
bijective with the unit sphere as codomain. No continuity of its inverse is required.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_122200

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev UnitSphere (n : ℕ) : Type := ↥(Metric.sphere (0 : Ambient n) 1)

theorem main :
    ∀ n : ℕ, 2 < n →
      ∃ (domain : Set (Ambient (n - 1))) (maps : Fin n → domain → UnitSphere n),
        (∀ i, Continuous (maps i) ∧ Function.Bijective (maps i)) ∧
          ∀ (x : domain) (i j : Fin n), i ≠ j →
            ⟪(maps i x : Ambient n), (maps j x : Ambient n)⟫_ℝ = 0 := by
  sorry

end OMA.S_mo_122200
