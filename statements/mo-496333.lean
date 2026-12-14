import Mathlib

/-! Source: https://mathoverflow.net/questions/496333 -/

namespace OMA.S_mo_496333

noncomputable def energy {G I : Type*} [Group G] [Fintype I] [DecidableEq I]
    (f : G → ℝ) (g : I → G) : ℝ :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, f (g i * (g j)⁻¹)) / 2

/-- A continuous symmetric pair potential minimized precisely by right translates of a prescribed finite subgroup. -/
theorem main : ∀ {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) [Fintype H] [DecidableEq H],
    ∃ f : G → ℝ, Continuous f ∧ (∀ x, f x⁻¹ = f x) ∧
      ∀ g : H → G, (∀ k : H → G, energy f g ≤ energy f k) ↔
        ∃ (a : G) (e : H ≃ H), ∀ i, g i = (e i : G) * a := by sorry

end OMA.S_mo_496333
