import Mathlib

namespace OMA.S_mo_283730

/-- Using Linear Programming as an iterative procedure.
Source: https://mathoverflow.net/questions/283730

An old optimum can be reused: if it violates the new inequality, it suffices
 to solve the old LP restricted to the new boundary hyperplane. Every feasible
 point of the extended LP can be improved or matched by moving toward the old
 optimum until the new boundary is reached. In contrast, even a feasible
 Euclidean projection onto that hyperplane need not be optimal.
-/
theorem main :
    (∀ {E : Type} [AddCommGroup E] [Module ℝ E]
      (S : Set E), Convex ℝ S → ∀ (c a : E →ₗ[ℝ] ℝ) (b : ℝ) (p : E),
      p ∈ S → (∀ x ∈ S, c x ≤ c p) →
      (a p ≤ b → ∀ x ∈ S, a x ≤ b → c x ≤ c p) ∧
      (b < a p → ∀ x ∈ S, a x ≤ b →
        ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
          let z := (1 - t) • x + t • p
          z ∈ S ∧ a z = b ∧ c x ≤ c z)) ∧
    (let S : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1}
     let c : ℝ × ℝ → ℝ := fun x => 2 * x.1 + x.2
     let a : ℝ × ℝ → ℝ := fun x => x.1 + x.2
     let p : ℝ × ℝ := (1, 1)
     let q : ℝ × ℝ := (1 / 2, 1 / 2)
     let d : (ℝ × ℝ) → ℝ := fun x => (x.1 - p.1)^2 + (x.2 - p.2)^2
     p ∈ S ∧ (∀ x ∈ S, c x ≤ c p) ∧ 1 < a p ∧ q ∈ S ∧ a q = 1 ∧
       (∀ x, a x = 1 → d q ≤ d x) ∧
       ∃ x ∈ S, a x ≤ 1 ∧ c q < c x) := by
  sorry

end OMA.S_mo_283730
